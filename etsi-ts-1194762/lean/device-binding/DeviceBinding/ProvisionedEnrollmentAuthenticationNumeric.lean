-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DomainSetupBudgetEnrollment
import DeviceBinding.ProvisionedEnrollmentAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The selected device and BBS collision losses when each chronological trial
includes the three public issuer-domain reads. -/
noncomputable def provisionedEnrollmentCollisionLoss (limbs cost roles T U V : Nat) : ℝ≥0∞ :=
  ((2 + limbs*(T+1)*2 + (roles+1)*(U+1)*3 : Nat) : ℝ≥0∞) *
    ((((4*cost+8) * ((4*cost+8)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) +
  V * ((((4*cost+6) * ((4*cost+6)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹))

/-- Selected public collision loss when each trial starts with the registered
schema cell and reads all three issuer-domain XMD inputs on the same table. -/
noncomputable def provisionedEnrollmentCollisionLossFromOne (limbs cost roles T U V : Nat) : ℝ≥0∞ :=
  ((2 + limbs*(T+1)*2 + (roles+1)*(U+1)*3 : Nat) : ℝ≥0∞) *
    ((((4*cost+8) * (4*cost+9) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) +
  V * ((((4*cost+6) * (4*cost+7) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹))

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (pg : PedGens G1)

/-- The six-game bound on actual provisioned byte verification, with a single
finite public-table footprint covering acceptance and the adaptive collision
trials. The collision loss accounts for the domain setup on the shared SHA table. -/
theorem provisioned_selected_read_authentication_numeric [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (original : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (originalParsed : ∀ d n, ParsedBindingTail pg (original d n))
    (verifier : ∀ d, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verifier d n)) (encodeNonce : Nonce → ByteArray)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : ∀ d, (issuers d).K → Nonce → InnerDigestNative.Observation Out limbs cfg.reps × SigningLog → Bool)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (nonzero : secret ≠ 0) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L)
    (hsg : ∀ a, ∀ n, (verifier a n).core.sg = sg)
    (domOK : ∀ a, ∀ n o, let v := verifier a n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = (issuers a).dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ a, ∀ n o, let v := verifier a n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ a, ∀ k n o, let v := verifier a n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = (issuers a).pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (framed : ∀ a, ∀ k n (o : InnerDigestNative.Observation (Out × (Fin 2 → Nat)) limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier a n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier a n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (point : ∀ d k n table sh o l,
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      registeredScore (profile := profile) pg (verifier d n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (verifier d n) table sh (parsed d n) (o,padAnswer table pad),l) =
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l))
    (sound : ∀ d k n table sh o l m,
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      evalVerifierReads table sh (read d ((issuers d).pk k) n o) = some m →
      Signing.MessageFresh l m →
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l) = true) :
    let actual := provisionedEnrolledReadVerifier payload issuers read secret outsideShake signedIndex
      enrollment.issuedLimbs pre wallet []
    let p := (adv (Prod.fst <$> runPublic actual (fun _ => none))).toReal
    let P := fun st n Q => padWallet pad (wallet st n Q)
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs cfg.reps
    let roles := Fintype.card (PARoles profile)
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let g := provisionedEnrollmentTrials (profile := profile) pg payload keys issuers verifier parsed encodeNonce
      GT HT valid schemaWidth secret outsideShake enrollment signedIndex pre P fallback T U V sg
    let recoveryError : ℝ≥0∞ := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) +
      provisionedEnrollmentCollisionLoss limbs cost roles T U V
    let publicError := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.named.recovery recoveryError)).toReal + g.named.issuer +
      publicError + p / (2^128 : Nat)) := by
  intro actual p P cost roles
  obtain ⟨acceptFootprint,bound⟩ := provisioned_selected_read_authentication (profile := profile) pg payload pad fits
    issuers original originalParsed verifier parsed encodeNonce read selected GT HT valid schemaWidth secret nonzero
    outsideShake enrollment signedIndex pre wallet fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V
    sg hsg domOK coreDecoded positions framed point sound
  obtain ⟨collisionFootprint,collisions⟩ := provisioned_enrolled_hashBad_le (profile := profile) pg payload fits issuers
    verifier parsed encodeNonce GT HT valid schemaWidth secret outsideShake signedIndex enrollment.issuedLimbs pre
    P fallback (qH+6) T U V (fun st n => padWallet_sha pad _ (shaBudget st n))
  refine ⟨acceptFootprint ∪ collisionFootprint, fun keys incl => ?_⟩
  intro g recoveryError publicError
  have found := collisions keys (Finset.subset_union_right.trans incl)
  change adv g.hashBad ≤ provisionedEnrollmentCollisionLoss limbs cost roles T U V at found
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

/-- Six concrete games bound the actual byte verifier with one registered SHA reply. -/
theorem provisioned_selected_read_authentication_numeric_from_one [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (original : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (originalParsed : ∀ d n, ParsedBindingTail pg (original d n))
    (verifier : ∀ d, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verifier d n)) (encodeNonce : Nonce → ByteArray)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : ∀ d, (issuers d).K → Nonce → InnerDigestNative.Observation Out limbs cfg.reps × SigningLog → Bool)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (nonzero : secret ≠ 0) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L)
    (hsg : ∀ a, ∀ n, (verifier a n).core.sg = sg)
    (domOK : ∀ a, ∀ n o, let v := verifier a n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = (issuers a).dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ a, ∀ n o, let v := verifier a n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ a, ∀ k n o, let v := verifier a n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = (issuers a).pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (framed : ∀ a, ∀ k n (o : InnerDigestNative.Observation (Out × (Fin 2 → Nat)) limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier a n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier a n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (seed : ByteArray) (digest : BindingDigest)
    (point : ∀ d k n table sh o l,
      table seed = digest →
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      registeredScore (profile := profile) pg (verifier d n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (verifier d n) table sh (parsed d n) (o,padAnswer table pad),l) =
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l))
    (sound : ∀ d k n table sh o l m,
      table seed = digest →
      d = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      evalVerifierReads table sh (read d ((issuers d).pk k) n o) = some m →
      Signing.MessageFresh l m →
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l) = true)
    (outsideBbs : readFirst bbsTag seed = none) (outsideDevice : readRole limbs cfg.reps seed = none) :
    let actual := provisionedEnrolledReadVerifier payload issuers read secret outsideShake signedIndex
      enrollment.issuedLimbs pre wallet []
    let p := (adv (Prod.fst <$> runPublic actual (Function.update (fun _ => none) seed (some digest)))).toReal
    let P := fun st n Q => padWallet pad (wallet st n Q)
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs cfg.reps
    let roles := Fintype.card (PARoles profile)
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let g := provisionedEnrollmentTrials (profile := profile) pg payload keys issuers verifier parsed encodeNonce
      GT HT valid schemaWidth secret outsideShake enrollment signedIndex pre P fallback T U V sg (fun x => Function.update (bbsOutsideBytes x) seed digest)
    let recoveryError : ℝ≥0∞ := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) +
      provisionedEnrollmentCollisionLossFromOne limbs cost roles T U V
    let publicError := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.named.recovery recoveryError)).toReal + g.named.issuer +
      publicError + p / (2^128 : Nat)) := by
  intro actual p P cost roles
  obtain ⟨acceptFootprint,bound⟩ := provisioned_selected_read_authentication_from_one (profile := profile) pg payload pad fits
    issuers original originalParsed verifier parsed encodeNonce read selected GT HT valid schemaWidth secret nonzero
    outsideShake enrollment signedIndex pre wallet fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V
    sg hsg domOK coreDecoded positions framed seed digest point sound outsideBbs outsideDevice
  obtain ⟨collisionFootprint,collisions⟩ := provisioned_enrolled_hashBad_le_from_one (profile := profile) pg payload fits issuers
    verifier parsed encodeNonce GT HT valid schemaWidth secret outsideShake signedIndex enrollment.issuedLimbs pre
    P fallback (qH+6) T U V (fun st n => padWallet_sha pad _ (shaBudget st n))
    seed digest outsideBbs outsideDevice
  refine ⟨acceptFootprint ∪ collisionFootprint, fun keys incl => ?_⟩
  intro g recoveryError publicError
  have found := collisions keys (Finset.subset_union_right.trans incl)
  change adv g.hashBad ≤ provisionedEnrollmentCollisionLossFromOne limbs cost roles T U V at found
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
