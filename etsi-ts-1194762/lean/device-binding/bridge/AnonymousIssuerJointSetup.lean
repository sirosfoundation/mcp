-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerSetupCalls
import DeviceBinding.AnonymousTwoEnrollmentIssuance

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary (embed resolve_embed)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}

namespace IssuerReceipt

/-- The registration fixes only the public key bytes and a non-identity
pairing point. There is deliberately no field for an installed domain. -/
structure Scalar (base : BbsEphRequest limbs N L) (bp2 : BlsG2) where
  x : BLSScalar
  valid : (x • bp2 : BlsG2).val ≠ 0
  wire : octets (encodeBlsG2Point (x • bp2 : BlsG2).val) = base.scope.issuerKey

variable {bp2 : BlsG2}

/-- Instantiate the issuer only after reading its three actual XMD cells. -/
def receiptSetup (base : BbsEphRequest limbs N L) (bp2 : BlsG2) (cells : VerifierReadAlists) :=
  {base.issuerSetup bp2 with hashToScalar := hash cells}

/-- Every reached setup is captured, including with an earlier history.
The installed domain agrees with *every* table extending the recorded reads. -/
theorem installed_of_calls (x : Scalar base bp2) (prior : List PrefixHashRead)
    {cells : VerifierReadAlists} {reads : List PrefixHashRead}
    (seen : (cells,reads) ∈ support (recordPrefixFrom (calls base) prior)) :
    capture base reads = some cells ∧ reads.length = prior.length + 3 ∧
      ∃ key : ConfiguredBbsSigningKey (receiptSetup base bp2 cells),
        (receiptSetup base bp2 cells).provisionKey x.x = some key ∧
        key.scalar = x.x ∧ key.publicKey.wire = base.scope.issuerKey ∧
        confirms cells key = true ∧
        ∀ H, Preserved reads H →
          key.domain = (bbsScalarView (toFieldWord (fixedExpand H
            (bytes (configuredDomainPayload base)) issuerDomainTag)) : BLSScalar) := by
  obtain ⟨captured, length⟩ := calls_captured prior seen
  obtain ⟨key, built, scalar, wire, confirmed⟩ := provision_captured bp2 x.x x.valid x.wire captured
  refine ⟨captured, length, key, built, scalar, wire, confirmed, ?_⟩
  intro H kept
  have domain := key.domainRead
  change hash cells bbsDomainDst
    (bbsDomainPayload key.publicKey.wire (frameCredentialHeader L base.scope.issuerSchema) base.generators) =
      some key.domain at domain
  rw [wire] at domain
  change issuerSetupScalar base cells = some key.domain at domain
  have atH := domain.symm.trans (congrArg (issuerSetupScalar base) (capture_rows captured kept))
  rw [issuerSetupScalar_read, issuerDomainRead_fixed] at atH
  exact Option.some.inj atH

private theorem cells_exact (base : BbsEphRequest limbs N L)
    (b0 b1 b2 : BindingDigest) :
    let k0 := b0Key (bytes (configuredDomainPayload base)) issuerDomainTag
    let k1 := blockKey b0.val 1 issuerDomainTag
    let k2 := blockKey (b0.val ^^^ b1.val) 2 issuerDomainTag
    let cells := verifierReadAlists [⟨.inl k0,b0⟩,⟨.inl k1,b1⟩,⟨.inl k2,b2⟩]
    issuerSetupScalar base cells =
      some (bbsScalarView (toFieldWord (output b1 b2)) : BLSScalar) := by
  intro k0 k1 k2 cells
  let reads : List PrefixHashRead := [.sha k2 b2, .sha k1 b1, .sha k0 b0]
  have got : capture base reads = some cells := by
    simp [capture,capturedCalls,reads,cells,k0,k1,k2,PrefixHashRead.shaAt,b0Key_ne_blockKey,blockKeys_round_ne]
  let H := fillSHA (fun q => PrefixHashRead.shaAt q reads) (fun _ => ⟨0, by decide⟩)
  have pres : Preserved reads H := preserved_fill _ _
  have h0 : H k0 = b0 := pres k0 b0 (by
    simp [PrefixHashRead.shaAt,reads,k0,k1,k2,b0Key_ne_blockKey])
  have h1 : H k1 = b1 := pres k1 b1 (by
    simp [PrefixHashRead.shaAt,reads,k1,k2,blockKeys_round_ne])
  have h2 : H k2 = b2 := pres k2 b2 (by simp [PrefixHashRead.shaAt,reads])
  rw [capture_rows got pres,issuerSetupScalar_read,issuerDomainRead_fixed]
  unfold fixedExpand
  change some (bbsScalarView (toFieldWord (output (H (blockKey (H k0).val 1 issuerDomainTag))
    (H (blockKey ((H k0).val ^^^ (H (blockKey (H k0).val 1 issuerDomainTag)).val) 2 issuerDomainTag)))) : BLSScalar) = _
  rw [h0]
  dsimp only [k1] at h1
  dsimp only [k2] at h2
  rw [h1,h2]

/-- The plain, uninstrumented issuer derives its scalar from native XMD. -/
def domainRead (base : BbsEphRequest limbs N L) : OracleComp MixedPublicReads BLSScalar :=
  embed ((fun w => (bbsScalarView w : BLSScalar)) <$>
    nativeExpand (bytes (configuredDomainPayload base)) issuerDomainTag)

/-- Program equality before sampling a single oracle reply. Both allow
the same initial cache, repeated reads and arbitrary continuations. -/
theorem calls_domain (base : BbsEphRequest limbs N L) :
    issuerSetupScalar base <$> calls base = some <$> domainRead base := by
  simp only [calls,domainRead,embed,nativeExpand,expand,raw,simulateQ_bind,
    simulateQ_spec_query,simulateQ_pure,map_bind,map_pure]
  apply bind_congr
  intro b0
  apply bind_congr
  intro b1
  apply bind_congr
  intro b2
  exact congrArg pure (cells_exact base b0 b1 b2)

/-- The issued scalar and registration bytes enter actual provisioning.
The scalar option at these bytes is the only possible reason for refusal. -/
theorem keyDomain (x : Scalar base bp2) (cells : VerifierReadAlists) :
    let setup := receiptSetup base bp2 cells
    (setup.provisionKey x.x).map (fun k => (k.scalar, k.domain)) =
      (fun d => (x.x, d)) <$> issuerSetupScalar base cells := by
  intro setup
  have yes : (x.x • setup.bp2 : BlsG2).val ≠ 0 := x.valid
  have atPoint : setup.domainAt (x.x • setup.bp2) = issuerSetupScalar base cells := by
    change hash cells bbsDomainDst
      (bbsDomainPayload (octets (encodeBlsG2Point (x.x • bp2 : BlsG2).val))
        (frameCredentialHeader L base.scope.issuerSchema) base.generators) = _
    rw [x.wire]
    rfl
  rw [← atPoint]
  unfold BbsIssuerSetup.provisionKey
  rw [dite_eq_left yes]
  split <;> rename_i eq <;> (conv_rhs => rw [eq])
  all_goals rfl

end IssuerReceipt
end DeviceBinding.AnonymousEnrollment.Search.Runtime
