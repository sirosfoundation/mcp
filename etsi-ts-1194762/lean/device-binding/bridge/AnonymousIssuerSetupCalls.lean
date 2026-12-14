-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerSetupSupport

/-! A separate issuer setup operation on the existing public read port.
The registered experiment does not call this operation automatically.
The lemmas here concern support and provisioning, without assigning a
new law to the issuer or conditioning any registered experiment. -/
namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting

set_option maxRecDepth 10000
set_option maxHeartbeats 600000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}

namespace IssuerReceipt

def calls (base : BbsEphRequest limbs N L) : OracleComp MixedPublicReads VerifierReadAlists := do
  let k0 := b0Key (bytes (configuredDomainPayload base)) issuerDomainTag
  let b0 ← MixedPublicReads.query (.inl (.inr k0))
  let k1 := blockKey b0.val 1 issuerDomainTag
  let b1 ← MixedPublicReads.query (.inl (.inr k1))
  let k2 := blockKey (b0.val ^^^ b1.val) 2 issuerDomainTag
  let b2 ← MixedPublicReads.query (.inl (.inr k2))
  pure (verifierReadAlists [⟨.inl k0,b0⟩,⟨.inl k1,b1⟩,⟨.inl k2,b2⟩])

theorem calls_budget (base : BbsEphRequest limbs N L) :
    IsQueryBoundP (calls base) prefixHashQuery 3 := by
  simp [calls, isQueryBoundP_query_bind_iff, prefixHashQuery]

private theorem recordPure {A : Type} (x : A) (log : List PrefixHashRead) :
    recordPrefixFrom (pure x) log = pure (x,log) := by
  simp [recordPrefixFrom]

/-- Every returned receipt is exactly what the existing logger will
recover, even if the setup starts with earlier calls in its log. -/
theorem calls_captured (log : List PrefixHashRead) {cells : VerifierReadAlists} {reads : List PrefixHashRead}
    (seen : (cells,reads) ∈ support (recordPrefixFrom (calls base) log)) :
    capture base reads = some cells ∧ reads.length = log.length + 3 := by
  simp only [calls,recordPrefixFrom_query,recordPure,mem_support_bind_iff,support_pure,
    Set.mem_singleton_iff,Prod.mk.injEq] at seen
  obtain ⟨b0,_,b1,_,b2,_,rfl,rfl⟩ := seen
  simp [capture,capturedCalls,recordPrefixRead,PrefixHashRead.shaAt,b0Key_ne_blockKey,blockKeys_round_ne]

private theorem freshSha (sh : ByteArray → Prefix128) (table : SharedShaXmd.Cache)
    (addr : ByteArray) (fresh : table addr = none) :
    runPublic (fixedMixedShake sh
      (MixedPublicReads.query (.inl (.inr addr)) : OracleComp MixedPublicReads BindingDigest)) table =
      (fun v => (v, Function.update table addr (some v))) <$> ($ᵗ BindingDigest) := by
  simp only [fixedMixedShake, simulateQ_spec_query, Signing.ReplayAuxiliary.resolve,
    runPublic, Signing.Table.impl, StateT.run, fresh]
  rfl

/-- Each three-call transcript occurs in support with the actual lazy
public SHA sampler, starting from the empty table. SHAKE is unused. -/
theorem calls_public (base : BbsEphRequest limbs N L) (H : ByteArray → BindingDigest)
    (sh : ByteArray → Prefix128) :
    ∃ reads cache, ((issuerSetupRows base H,reads),cache) ∈ support
      (runPublic (fixedMixedShake sh (recordPrefix (calls base))) (fun _ => none)) ∧
      capture base reads = some (issuerSetupRows base H) := by
  let k0 := b0Key (bytes (configuredDomainPayload base)) issuerDomainTag
  let k1 := blockKey (H k0).val 1 issuerDomainTag
  let k2 := blockKey ((H k0).val ^^^ (H k1).val) 2 issuerDomainTag
  let c0 : SharedShaXmd.Cache := Function.update (fun _ => none) k0 (some (H k0))
  let c1 := Function.update c0 k1 (some (H k1))
  let c2 := Function.update c1 k2 (some (H k2))
  let reads : List PrefixHashRead := [.sha k2 (H k2),.sha k1 (H k1),.sha k0 (H k0)]
  have first : c0 k1 = none := Function.update_of_ne (b0Key_ne_blockKey _ _ _ _).symm _ _
  have second : c1 k2 = none := by
    rw [show c1 = Function.update c0 k1 (some (H k1)) from rfl,
      Function.update_of_ne (blockKeys_round_ne _ _ _ _).symm]
    exact Function.update_of_ne (b0Key_ne_blockKey _ _ _ _).symm _ _
  have seen : ((issuerSetupRows base H,reads),c2) ∈ support
      (runPublic (fixedMixedShake sh (recordPrefix (calls base))) (fun _ => none)) := by
    simp only [recordPrefix,calls,recordPrefixFrom_query,recordPure,rawRun_bindFixed]
    rw [freshSha sh (fun _ => none) k0 rfl,bind_map_left,mem_support_bind_iff]
    refine ⟨H k0,by simp,?_⟩
    dsimp only
    rw [freshSha sh c0 k1 first,bind_map_left,mem_support_bind_iff]
    refine ⟨H k1,by simp,?_⟩
    dsimp only
    rw [freshSha sh c1 k2 second,bind_map_left,mem_support_bind_iff]
    refine ⟨H k2,by simp,?_⟩
    have width : issuerDomainTag.size ≤ 255 := by decide
    simp only [issuerSetupRows,fixedSourceXmdReadTrace,ite_eq_right (Nat.not_lt.mpr width),
      fixedMixedShake,runPublic,simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff]
    rfl
  have logged := (recordPrefixFrom_sha_sound (calls base) sh [] (fun _ => none) (fun _ => rfl) seen).1
  exact ⟨reads,c2,seen,(calls_captured [] logged).1⟩

/-- Provision after obtaining the receipt. The scalar, public bytes,
generators, header and pairing base stay fixed. Only the issuer callback
is supplied from the captured transcript, so this is a table-indexed
setup, not the pre-existing independent key-generation law. -/
theorem provision_captured (bp2 : BlsG2) (scalar : BLSScalar)
    (nonidentity : (scalar • bp2 : BlsG2).val ≠ 0)
    (wire : octets (encodeBlsG2Point (scalar • bp2 : BlsG2).val) = base.scope.issuerKey)
    {cells : VerifierReadAlists} {reads : List PrefixHashRead} (seen : capture base reads = some cells) :
    let setup := {base.issuerSetup bp2 with hashToScalar := hash cells}
    ∃ k : ConfiguredBbsSigningKey setup, setup.provisionKey scalar = some k ∧
      k.scalar = scalar ∧ k.publicKey.wire = base.scope.issuerKey ∧ confirms cells k = true := by
  intro setup
  obtain ⟨d,h⟩ : ∃ d, issuerSetupScalar base cells = some d := by
    rw [capture_rows seen (preserved_fill reads (fun _ => ⟨0, by decide⟩)),issuerSetupScalar_read]
    exact ⟨_,rfl⟩
  have domain : setup.domainAt (scalar • setup.bp2) = some d := by
    change hash cells bbsDomainDst
      (bbsDomainPayload (octets (encodeBlsG2Point (scalar • bp2 : BlsG2).val))
        (frameCredentialHeader L base.scope.issuerSchema) base.generators) = some d
    rw [wire]
    exact h
  rw [BbsIssuerSetup.provisionKey_of_domain setup _ nonidentity domain]
  exact ⟨_,rfl,rfl,wire,confirms_of_hash _ _ rfl⟩

/-- Provisioning from the actual public replies always succeeds for the
given nonidentity scalar and registered public bytes. This construction
has no rejection step on the domain value. -/
theorem calls_can_provision (bp2 : BlsG2) (scalar : BLSScalar)
    (nonidentity : (scalar • bp2 : BlsG2).val ≠ 0)
    (wire : octets (encodeBlsG2Point (scalar • bp2 : BlsG2).val) = base.scope.issuerKey)
    (sh : ByteArray → Prefix128) {cells : VerifierReadAlists} {reads : List PrefixHashRead} {cache : SharedShaXmd.Cache}
    (seen : ((cells,reads),cache) ∈ support
      (runPublic (fixedMixedShake sh (recordPrefix (calls base))) (fun _ => none))) :
    let setup := {base.issuerSetup bp2 with hashToScalar := hash cells}
    capture base reads = some cells ∧
      (∀ q, PrefixHashRead.shaAt q reads = cache q) ∧
      ∃ k : ConfiguredBbsSigningKey setup, setup.provisionKey scalar = some k ∧
        k.scalar = scalar ∧ k.publicKey.wire = base.scope.issuerKey ∧ confirms cells k = true := by
  obtain ⟨logged,agrees⟩ := recordPrefixFrom_sha_sound (calls base) sh [] (fun _ => none) (fun _ => rfl) seen
  have captured := (calls_captured [] logged).1
  exact ⟨captured,agrees,provision_captured bp2 scalar nonidentity wire captured⟩

/-- An independent registered issuer cannot make confirmation true on
all possible replies. A complete recorded run of the setup operation
can fail even if the first two replies stay fixed. This is a support
statement, without a claim that the subsequent verifier accepts. -/
theorem calls_can_reject {bp2 : BlsG2} (key : ConfiguredBbsSigningKey (base.issuerSetup bp2))
    (wire : key.publicKey.wire = base.scope.issuerKey) (H : ByteArray → BindingDigest)
    (sh : ByteArray → Prefix128) :
    ∃ H' : ByteArray → BindingDigest,
      (∀ q, q ≠ issuerLastAddress H (bytes (configuredDomainPayload base)) → H' q = H q) ∧
      ∃ reads cache, ((issuerSetupRows base H',reads),cache) ∈ support
        (runPublic (fixedMixedShake sh (recordPrefix (calls base))) (fun _ => none)) ∧
        capture base reads = some (issuerSetupRows base H') ∧
        confirms (issuerSetupRows base H') key = false := by
  have installed := key.publicKey.domainRead
  change base.hashToScalar bbsDomainDst
    (bbsDomainPayload key.publicKey.wire (frameCredentialHeader L base.scope.issuerSchema) base.generators) =
      some key.domain at installed
  rw [wire] at installed
  obtain ⟨H',kept,unequal⟩ := issuerSetupRows_can_differ (base := base) H key.domain installed
  obtain ⟨reads,cache,seen,captured⟩ := calls_public base H' sh
  refine ⟨H',kept,reads,cache,seen,captured,?_⟩
  apply Bool.eq_false_iff.mpr
  intro confirmed
  exact unequal ((confirms_scalar confirmed wire).trans installed.symm)

end IssuerReceipt

end DeviceBinding.AnonymousEnrollment.Search.Runtime
