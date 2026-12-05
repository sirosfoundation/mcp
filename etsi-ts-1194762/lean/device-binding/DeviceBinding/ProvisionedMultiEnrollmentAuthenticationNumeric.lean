-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ProvisionedMultiEnrollmentAuthentication
import DeviceBinding.ProvisionedEnrollmentAuthenticationNumeric

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket MultiEnrollmentPreNonce ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The chronological collisions charge the three issuer-domain reads and,
when present, the one previously registered exterior SHA reply. -/
noncomputable def provisionedMultiEnrollmentCollisionLoss (limbs cost roles T U V : Nat) {reps : Nat} :
    Option (ProvisionedEnrollmentSeed limbs reps) → ℝ≥0∞
  | none => provisionedEnrollmentCollisionLoss limbs cost roles T U V
  | some _ => provisionedEnrollmentCollisionLossFromOne limbs cost roles T U V

variable {Id G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (registry : PresentationEnrollmentRegistry Id L cfg.bx limbs) (pg : PedGens G1)

/-- Charge the real collision event of the multi-enrollment experiment to the
same chronological public-query bound as the routed issuer sees. -/
theorem provisioned_multiEnrollment_hashBad_le [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (fits : limbs*cfg.reps ≤ 65536) (issuers : Nat → Issuer BLSScalar G1 L)
    (v : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (v d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128)
    (pre : ∀ d, Pre (Id := Id) (G1 := G1) (L := L) (State := State) (issuers d).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (qH T U V : Nat)
    (budget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (sg : SigGens G1 L) (seed : Option (ProvisionedEnrollmentSeed limbs cfg.reps)) :
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      let g := provisionedMultiEnrollmentTrials (profile := profile) registry pg payload keys issuers v parsed encodeNonce
        GT HT valid schemaWidth secret outsideShake pre wallet fallback T U V sg seed
      adv g.hashBad ≤ provisionedMultiEnrollmentCollisionLoss limbs cost (Fintype.card (PARoles profile)) T U V seed := by
  cases seed with
  | none =>
    exact provisioned_routed_hashBad_le (profile := profile) pg payload fits issuers v parsed encodeNonce GT HT valid
      schemaWidth secret outsideShake (Fin.elim0 : Fin 0 → Fin L) []
      (fun d => multiEnrollmentCaller registry (issuers d) (pre d)) wallet fallback qH T U V budget
  | some seed =>
    exact provisioned_routed_hashBad_le_from_one (profile := profile) pg payload fits issuers v parsed encodeNonce GT HT valid
      schemaWidth secret outsideShake (Fin.elim0 : Fin 0 → Fin L) []
      (fun d => multiEnrollmentCaller registry (issuers d) (pre d)) wallet fallback qH T U V budget
      seed.address seed.digest seed.outsideBbs seed.outsideDevice

/-- The provisioned source bound with all public SHA collisions charged to a
fixed numerical allowance for the selected initial cache. -/
theorem provisioned_multiEnrollment_read_authentication_numeric [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (original : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (originalParsed : ∀ d n, ParsedBindingTail pg (original d n))
    (v : ∀ d, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (v d n)) (encodeNonce : Nonce → ByteArray)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : ∀ d, (issuers d).K → Nonce → InnerDigestNative.Observation Out limbs cfg.reps × SigningLog → Bool)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (nonzero : secret ≠ 0) (outsideShake : ByteArray → Prefix128)
    (target : Id) (separates : registry.Separates target) (publicKey : registry.publicKey target = secret • p256Generator)
    (pre : ∀ d, Pre (Id := Id) (G1 := G1) (L := L) (State := State) (issuers d).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ d n, (v d n).core.sg = sg)
    (domOK : ∀ d n o, let w := v d n
      w.ok o = true → w.core.domain ((w.scalar 0).statement o) = (issuers d).dom (w.core.pk ((w.scalar 0).statement o)))
    (coreDecoded : ∀ d n o, let w := v d n
      w.ok o = true → w.core.commitments ((w.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded w.codec (w.device.statement o)).coreCommitments)
    (positions : ∀ d k n o, let w := v d n
      w.ok o = true → w.core.pk ((w.scalar 0).statement o) = (issuers d).pk k →
      ∃ len : (w.core.committedIndexes ((w.scalar 0).statement o)).length = coreCount,
        ∀ j, (w.core.committedIndexes ((w.scalar 0).statement o))[(w.codec.request.corePosition j).val]'
          (by simpa only [len] using (w.codec.request.corePosition j).isLt) = registry.deviceIndex j)
    (checkedSelector : ∀ d n o, let w := v d n
      w.ok o = true → (registry.selectorIndex, registry.selector target) ∈ w.core.disclosed ((w.scalar 0).statement o))
    (framed : ∀ d k n (o : InnerDigestNative.Observation (Out × (Fin 2 → Nat)) limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (v d n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ salt m hn, innerMessage pg (v d n) o.1.output = deviceMessageAddress salt m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (seed : Option (ProvisionedEnrollmentSeed limbs cfg.reps))
    (point : ∀ d k n table sh o l,
      (∀ key digest, ProvisionedEnrollmentSeed.cache seed key = some digest → table key = digest) →
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      registeredScore (profile := profile) pg (v d n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (v d n) table sh (parsed d n) (o,padAnswer table pad),l) =
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l))
    (sound : ∀ d k n table sh o l m,
      (∀ key digest, ProvisionedEnrollmentSeed.cache seed key = some digest → table key = digest) →
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      evalVerifierReads table sh (read d ((issuers d).pk k) n o) = some m → Signing.MessageFresh l m →
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l) = true) :
    let actual := provisionedMultiEnrolledReadVerifier registry payload issuers read secret outsideShake pre wallet []
    let p := (adv (Prod.fst <$> runPublic actual (ProvisionedEnrollmentSeed.cache seed))).toReal
    let P := fun st n Q => padWallet pad (wallet st n Q)
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs cfg.reps
    let roles := Fintype.card (PARoles profile)
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let g := provisionedMultiEnrollmentTrials (profile := profile) registry pg payload keys issuers v parsed encodeNonce
      GT HT valid schemaWidth secret outsideShake pre P fallback T U V sg seed
    let recoveryError : ℝ≥0∞ := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) +
      provisionedMultiEnrollmentCollisionLoss limbs cost roles T U V seed
    let publicError := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.named.recovery recoveryError)).toReal + g.named.issuer +
      publicError + p / (2^128 : Nat)) := by
  intro actual p P cost roles
  obtain ⟨acceptFootprint, bound⟩ := provisioned_multiEnrollment_read_authentication (profile := profile) registry pg payload pad fits
    issuers original originalParsed v parsed encodeNonce read selected GT HT valid schemaWidth secret nonzero outsideShake
    target separates publicKey pre wallet fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V sg hsg
    domOK coreDecoded positions checkedSelector framed seed point sound
  obtain ⟨collisionFootprint, collisions⟩ := provisioned_multiEnrollment_hashBad_le (profile := profile) registry pg payload
    fits issuers v parsed encodeNonce GT HT valid schemaWidth secret outsideShake pre P fallback (qH+6) T U V
    (fun st n => padWallet_sha pad _ (shaBudget st n)) sg seed
  refine ⟨acceptFootprint ∪ collisionFootprint, fun keys incl => ?_⟩
  intro g recoveryError publicError
  have found : adv g.hashBad ≤ provisionedMultiEnrollmentCollisionLoss limbs cost roles T U V seed :=
    collisions keys (Finset.subset_union_right.trans incl)
  let replayLoss : ℝ≥0∞ := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))
  have grow : g.named.recovery (replayLoss + adv g.hashBad) ≤ g.named.recovery recoveryError := by
    unfold EnrollmentTrials.recovery recoveryError
    exact add_le_add le_rfl (add_le_add le_rfl found)
  have clipped := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left 1 _))
    (min_le_min (show (1 : ℝ≥0∞) ≤ 1 from le_rfl) grow)
  have prior : p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.named.recovery (replayLoss + adv g.hashBad))).toReal +
      g.named.issuer + publicError + p / (2^128 : Nat)) :=
    bound keys (Finset.subset_union_left.trans incl)
  exact prior.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add clipped le_rfl) le_rfl) le_rfl) (by positivity))

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
