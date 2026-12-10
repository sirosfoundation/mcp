-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousMatchedRecovery
import DeviceBinding.NonceFamilyObserver

/-! # Registered byte readback for anonymous recovery

The full verifier supplies its accepted envelope on the public hash ports.
On that same input, the registered BBS/EPH reader selects the credential and
device plugin, decodes its commitment vector, and reads the signed indexes
in the device attribute order. The full source acceptance premise is explicit.
-/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp Socket CanonicalFourSlot AcceptedTranscript SharedShaReplay
open SharedShaXmd SharedShaReplay.AuxiliaryCommon

variable {honest controlled L limbs coreCount : Nat} {PK : Type}

private noncomputable def registeredViewFrom (base : BbsEphRequest limbs coreCount L)
    (request : AnnexPresentationRequest) (wire : ByteArray) (result : Option Octets) :
    Option (AcceptedView BlsG1 L limbs) := do
  let envelope ← result
  let ⟨registration, o⟩ ← readRegisteredBbsEphOutput base request envelope wire
  let layout := registration.native.layout.layout
  pure (canonicalAcceptedView (bbsEphDevicePort registration.native) o o.bbs.statement.domain
    (layout.indexes ∘ layout.position))

/-- An accepted full source call supplies its envelope at the original public
inputs. Rejection, failed registration or failed selected parsing rejects. -/
noncomputable def registeredMode1Reader (base : BbsEphRequest limbs coreCount L)
    (request : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets)) :
    Mode1Reader PK ByteArray BlsG1 L limbs :=
  fun p pk nonce wire => registeredViewFrom base (request p pk nonce) wire <$> full p pk nonce wire

/-- At fixed public tables this is the digest read in the last step of
the frozen original experiment, at the exact returned signing message. -/
def retainedReadAt {G1 Nonce : Type} (read : Mode1Reader PK Nonce G1 L limbs)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (p : Profile)
    (pk : PK) (nonce : Nonce) (wire : ByteArray) : Option (RetainedAcceptance G1 L limbs) :=
  (evalVerifierReads table shake (read p pk nonce wire)).map fun view =>
    ⟨view, table view.target.message⟩

variable {base : BbsEphRequest limbs coreCount L} {schema : Schema L base.transfer.bx limbs}
variable {I : Issuer BLSScalar BlsG1 L}
variable (request : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (orig : Original schema I.PK ByteArray BlsG1 honest controlled)
local notation "req" => request orig.profile orig.issuerKey orig.nonce
variable (registration : AnnexRequestRegistration base (request orig.profile orig.issuerKey orig.nonce))
local notation "r" => registration.native
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable (otherScalar : Fin 2 → ScalarVerifierPort (BbsEphOutput registration.native))
variable (honestKey : ∀ k, orig.issuerKey = I.pk k → base.issuer = I.sk k • bp2)
variable (nondegenerate : ∀ point : BlsG1, pairing point bp2 = 0 → point = 0)
variable (otherPlugins : (i : Fin 2) → ScalarPluginPort (otherScalar i) base.pedersen)
variable (outsideChecks : BbsEphOutput registration.native → Bool)
local notation "V" => bbsEphPreNonceVerifier r pairing bp2 otherScalar orig.issuerKey honestKey
  nondegenerate otherPlugins outsideChecks
local notation "tailRead" => bbsEphPreNonceVerifier_parsedTail r pairing bp2 otherScalar orig.issuerKey
  honestKey nondegenerate otherPlugins outsideChecks

/-- The selected reader derives the source correspondence on the accepted
wire. The original snapshot and the replay observation use the same SHA
and SHAKE tables. Issuer-domain provisioning and the EV-3 schema layout
are the configured values. -/
theorem registeredMode1_matchedOriginal (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (envelope : Octets) (o : BbsEphOutput r)
    (source : evalVerifierReads table shake (full orig.profile orig.issuerKey orig.nonce orig.presentation) =
      some envelope)
    (dispatch : readRegisteredBbsEphOutput base req envelope orig.presentation = some ⟨registration,o⟩)
    (sampled : (req).nonce = orig.nonce)
    (snapshot : orig.accepted = retainedReadAt (registeredMode1Reader base request full) table shake orig.profile
      orig.issuerKey orig.nonce orig.presentation)
    (domain : base.hashToScalar bbsDomainDst
      (bbsDomainPayload base.scope.issuerKey (frameCredentialHeader L base.scope.issuerSchema) base.generators) =
      some orig.issuerDomain)
    (index : (r).layout.layout.limbsSignedIndex = schema.deviceIndex) :
    let obs := fixedObservation (profile := orig.profile) base.pedersen V table shake tailRead o
    ∃ accepted, MatchedOriginal base.pedersen V orig accepted obs ∧ o.presentation = orig.presentation ∧
      ∃ statement holderNonce, accepted.view.target.message = annexSigningMessageAddress statement orig.nonce holderNonce ∧
        16 ≤ orig.nonce.size ∧ 32 ≤ holderNonce.size := by
  intro obs
  let selected := canonicalAcceptedView (bbsEphDevicePort r) o o.bbs.statement.domain
    ((r).layout.layout.indexes ∘ (r).layout.layout.position)
  let accepted : RetainedAcceptance BlsG1 L limbs := ⟨selected, table selected.target.message⟩
  have seen : orig.accepted = some accepted := by
    rw [snapshot]
    unfold retainedReadAt registeredMode1Reader evalVerifierReads
    rw [simulateQ_map]
    change (registeredViewFrom base req orig.presentation (evalVerifierReads table shake
      (full orig.profile orig.issuerKey orig.nonce orig.presentation))).map _ = _
    rw [source]
    simp [registeredViewFrom, dispatch, selected, accepted]
  have dom : o.bbs.statement.domain = orig.issuerDomain :=
    Option.some.inj (o.configuredDomainReply.symm.trans domain)
  have positions : (r).layout.layout.indexes ∘ (r).layout.layout.position = schema.deviceIndex :=
    (funext (r).layout.layout.atPosition).trans index
  obtain ⟨len, atPos⟩ := bbsEphPreNonceVerifier_positions r pairing bp2 otherScalar orig.issuerKey honestKey
    nondegenerate otherPlugins outsideChecks o
  have matched : MatchedOriginal base.pedersen V orig accepted obs := by
    refine ⟨seen, ?_, rfl, dom, ?_, len, ?_⟩
    · change canonicalAcceptedView _ o _ _ = canonicalAcceptedView _ o _ _
      rw [dom, positions]
      rfl
    · exact bbsEphPreNonceVerifier_coreDecoded r pairing bp2 otherScalar orig.issuerKey honestKey
        nondegenerate otherPlugins outsideChecks o
    · intro j
      exact (atPos j).trans (congrFun index j)
  obtain ⟨bytes, _, frame⟩ := registeredBbsEph_signingFrame dispatch sampled
  exact ⟨accepted, matched, bytes, frame⟩

end DeviceBinding.AnonymousEnrollment
