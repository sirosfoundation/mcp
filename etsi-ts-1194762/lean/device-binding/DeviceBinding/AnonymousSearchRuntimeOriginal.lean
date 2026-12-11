-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchRuntimePorts
import DeviceBinding.AnonymousSearchPickedIssuance

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {L limbs N honest controlled : Nat} (base : BbsEphRequest limbs N L)
local notation "Out" => SelectedOutput base
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ a : BlsG1, pairing a bp2 = 0 → a = 0)
variable (other : Fin 2 → ScalarVerifierPort (SelectedOutput base))
variable (plugins : (i : Fin 2) → ScalarPluginPort (other i) base.pedersen)
variable (ok : SelectedOutput base → Bool)
local notation "I" => (base.issuerSetup bp2).issuerModel keyGen key sign
local notation "V" => verifier base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "tail" => parsedTail base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "Obs" => InnerDigestNative.Observation Out limbs base.transfer.reps
variable (req : Profile → (ConfiguredBbsPublicKey (base.issuerSetup bp2)) → ByteArray → AnnexPresentationRequest)
variable (source : Profile → (ConfiguredBbsPublicKey (base.issuerSetup bp2)) → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable {schema : Schema L base.transfer.bx limbs}
variable (orig : Original schema (ConfiguredBbsPublicKey (base.issuerSetup bp2)) ByteArray BlsG1 honest controlled)
local notation "request" => req orig.profile orig.issuerKey orig.nonce

/-- A successful physical read recovers the source envelope, dispatch,
registered nonce width, and concrete ordered issuance indexes on that wire. -/
theorem matchedOriginal (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (a : Obs)
    (sampled : (request).nonce = orig.nonce)
    (domain : orig.issuerDomain = issuer.domain)
    (indexes : base.layout.layout.limbsSignedIndex = schema.deviceIndex)
    (snapshot : orig.accepted = retainedReadAt (registeredMode1Reader base req source) table shake
      orig.profile orig.issuerKey orig.nonce orig.presentation)
    (actual : evalVerifierReads table shake (parsedReadback base req source I V tail orig.profile orig.issuerKey orig.nonce orig.presentation) = some a) :
    ∃ accepted, MatchedOriginal base.pedersen V orig accepted a ∧
      (V).core.pk (((V).scalar 0).statement a.output) = issuer ∧
      a.output.2.presentation = orig.presentation ∧
      ∃ statement holderNonce, accepted.view.target.message = annexSigningMessageAddress statement orig.nonce holderNonce ∧
        16 ≤ orig.nonce.size ∧ 32 ≤ holderNonce.size := by
  obtain ⟨env,reg,out,sourceOK,dispatch,oa⟩ := selectedReadback base I V tail req source orig.profile orig.issuerKey orig.nonce shake
    table orig.presentation a actual
  let o : Out := ⟨(request).nonce,out⟩
  let view := canonicalAcceptedView (bbsEphDevicePort reg.native) out out.bbs.statement.domain
    (reg.native.layout.layout.indexes ∘ reg.native.layout.layout.position)
  let accepted : RetainedAcceptance BlsG1 L limbs := ⟨view,table view.target.message⟩
  have seen : orig.accepted = some accepted := by
    rw [snapshot]
    unfold retainedReadAt registeredMode1Reader evalVerifierReads
    rw [simulateQ_map]
    change ((do
      let e ← evalVerifierReads table shake (source orig.profile orig.issuerKey orig.nonce orig.presentation)
      let ⟨r,u⟩ ← readRegisteredBbsEphOutput base request e orig.presentation
      pure (canonicalAcceptedView (bbsEphDevicePort r.native) u u.bbs.statement.domain
        (r.native.layout.layout.indexes ∘ r.native.layout.layout.position))) : Option _).map _ = _
    rw [sourceOK]
    change ((readRegisteredBbsEphOutput base request env orig.presentation).bind _).map _ = _
    rw [dispatch]
    rfl
  have width : o.1.size ≤ 64 := reg.native_bounds.2.2.2.1
  obtain ⟨pkEq,domEq,commits,indexEq⟩ := configuration base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok o width
  have dom : out.bbs.statement.domain = orig.issuerDomain := domEq.trans domain.symm
  have positions : reg.native.layout.layout.indexes ∘ reg.native.layout.layout.position = schema.deviceIndex :=
    (funext reg.native.layout.layout.atPosition).trans indexes
  rw [oa]
  have original : MatchedOriginal base.pedersen V orig accepted
      (fixedObservation (profile := orig.profile) base.pedersen V table shake tail o) := by
    refine ⟨seen,?_,rfl,domEq.trans domain.symm,commits,?_,?_⟩
    · change canonicalAcceptedView (bbsEphDevicePort reg.native) out out.bbs.statement.domain _ = _
      rw [dom,positions]
      exact sameView base o _ _
    · change ((V).core.committedIndexes (((V).scalar 0).statement o)).length = _
      rw [indexEq,List.length_ofFn]
    · intro j
      change ((V).core.committedIndexes (((V).scalar 0).statement o))[((V).codec.request.corePosition j).val]'(by rw [indexEq,List.length_ofFn]; exact ((V).codec.request.corePosition j).isLt) = _
      simp only [indexEq,List.getElem_ofFn]
      exact (base.layout.layout.atPosition j).trans (congrFun indexes j)
  obtain ⟨bytes,_,framed⟩ := registeredBbsEph_signingFrame dispatch sampled
  exact ⟨accepted,original,pkEq,bytes,framed⟩

end DeviceBinding.AnonymousEnrollment.Search.Runtime
