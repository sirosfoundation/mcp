-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ProvisionedEnrollmentAuthenticationRead
import DeviceBinding.ProvisionedEnrollmentQuadratic
import DeviceBinding.ProvisionedEnrollmentRecovery
import DeviceBinding.RandomEnrollmentRead

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The six games and the public-hash collision event after dependent
issuer provisioning. -/
structure ProvisionedEnrollmentTrials where
  named : EnrollmentTrials
  hashBad : ProbComp Bool

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (pg : PedGens G1)

/-- Each named game takes its issuer and outside SHA table from the same public
setup draw, and the two public-hash collision cases run on their shared replay
record. -/
noncomputable def provisionedEnrollmentTrials [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (keys : Finset ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (verifier : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verifier d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (T U V : Nat) (sg : SigGens G1 L)
    (outside : (↥keys → BindingDigest) → ByteArray → BindingDigest := bbsOutsideBytes) :
    ProvisionedEnrollmentTrials :=
  let draw := $ᵗ (↥keys → BindingDigest)
  let domain := fun x : ↥keys → BindingDigest =>
    bbsScalarView (toFieldWord (fixedExpand (outside x) payload issuerDomainTag))
  let recovery := fun x => enrolledRecoveryGamesAtExterior (profile := profile) pg (verifier (domain x)) (parsed (domain x))
    encodeNonce GT HT valid schemaWidth (outside x) secret outsideShake signedIndex enrollment.issuedLimbs
    (pre (domain x)) wallet fallback T U V
  let bbs := fun x => registeredEnrollmentGames (profile := profile) pg (verifier (domain x)) (parsed (domain x))
    encodeNonce GT HT valid schemaWidth (outside x) secret outsideShake enrollment signedIndex (pre (domain x))
    wallet [] T U V sg
  ⟨⟨draw >>= fun x => (recovery x).strong,
    draw >>= fun x => (recovery x).tomRelation,
    draw >>= fun x => (recovery x).deviceRelation,
    draw >>= fun x => (bbs x).forge,
    draw >>= fun x => (bbs x).key,
    draw >>= fun x => (bbs x).relation⟩,
   draw >>= fun x => (recovery x).hashBad⟩

private theorem probability_clip {P : ProbComp Bool} {err : ℝ≥0∞} (bound : adv P ≤ err) :
    (adv P).toReal ≤ (min 1 err).toReal :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
    (le_min (prEvent_le_one _) bound)

/-- Actual selected byte verification with dependent issuer provisioning. The
ordinary lazy public table covers the setup and all original wallet and verifier
reads. The public hash collision probability stays explicit. -/
theorem provisioned_selected_read_authentication [DecidableEq G1] [DecidableEq Tom]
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
    let recoveryError : ℝ≥0∞ := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + adv g.hashBad
    let publicError := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.named.recovery recoveryError)).toReal + g.named.issuer +
      publicError + p / (2^128 : Nat)) := by
  intro actual p P cost roles
  obtain ⟨footprint,bound⟩ := provisioned_read_quadratic (profile := profile) pg payload fits issuers verifier parsed
    encodeNonce GT HT valid schemaWidth secret outsideShake enrollment signedIndex pre P [] (qH+6) qG
    (fun st n => padWallet_sha pad _ (shaBudget st n)) (fun st n => padWallet_shake pad _ (shakeBudget st n))
    ht hx T U hb V sg hsg domOK coreDecoded positions framed
  have included := provisionedEnrolledReadVerifier_le_padded (profile := profile) pg payload pad issuers original
    originalParsed verifier parsed encodeNonce read selected GT HT valid schemaWidth secret outsideShake signedIndex
    enrollment.issuedLimbs pre wallet [] point sound
  refine ⟨footprint, fun keys incl => ?_⟩
  intro g recoveryError publicError
  let draw := $ᵗ (↥keys → BindingDigest)
  let game := fun x : ↥keys → BindingDigest =>
    let outside := bbsOutsideBytes x
    let d := bbsScalarView (toFieldWord (fixedExpand outside payload issuerDomainTag))
    registeredEnrollmentGames (profile := profile) pg (verifier d) (parsed d) encodeNonce GT HT valid schemaWidth
      outside secret outsideShake enrollment signedIndex (pre d) P [] T U V sg
  let kept := draw >>= fun x => (game x).kept
  have recovery := provisioned_enrolled_kept_le_recovery (profile := profile) pg payload keys issuers verifier parsed
    encodeNonce fits GT HT valid schemaWidth secret nonzero outsideShake enrollment signedIndex pre P fallback s T U V
    (fun st n => padWallet_sign pad _ (signBudget st n)) framed sg
  have groupLoss (a b c v h : ℝ≥0∞) : (a + v) + (b + c) + h = a + b + c + (v + h) := by ac_rfl
  have keepLe : adv kept ≤ g.named.recovery recoveryError := by
    change adv kept ≤ (adv g.named.strong + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv g.named.tomRelation + adv g.named.deviceRelation) + adv g.hashBad at recovery
    rw [groupLoss] at recovery
    exact recovery
  have cap := probability_clip keepLe
  have rate := ENNReal.toReal_mono (prEvent_ne_top _) included
  have lift := authentication_bound_of_event_le ENNReal.toReal_nonneg rate
    (by positivity : 0 ≤ ((qG+1 : Nat) : ℝ)) (by positivity) (bound keys incl)
  have regroup (a b c d : ℝ) : a + b + c + d = a + (b + c + d) := by ac_rfl
  have h : p^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((adv kept).toReal + (adv g.named.issuerForge).toReal + (adv g.named.issuerKey).toReal +
       (adv g.named.bbsRelation).toReal + publicError + p / (2^128 : Nat)) := lift
  rw [regroup (adv kept).toReal (adv g.named.issuerForge).toReal (adv g.named.issuerKey).toReal
    (adv g.named.bbsRelation).toReal] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add cap le_rfl) le_rfl) le_rfl) (by positivity))

/-- The seeded byte-verifier bound retaining the exact selected collision event. -/
theorem provisioned_selected_read_authentication_from_one [DecidableEq G1] [DecidableEq Tom]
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
    let recoveryError : ℝ≥0∞ := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + adv g.hashBad
    let publicError := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.named.recovery recoveryError)).toReal + g.named.issuer +
      publicError + p / (2^128 : Nat)) := by
  intro actual p P cost roles
  obtain ⟨footprint,bound⟩ := provisioned_read_quadratic_from_one (profile := profile) pg payload fits issuers verifier parsed
    encodeNonce GT HT valid schemaWidth secret outsideShake enrollment signedIndex pre P [] (qH+6) qG
    (fun st n => padWallet_sha pad _ (shaBudget st n)) (fun st n => padWallet_shake pad _ (shakeBudget st n))
    ht hx T U hb V sg hsg domOK coreDecoded positions framed seed digest outsideBbs outsideDevice
  have included := provisionedEnrolledReadVerifier_le_padded_from (profile := profile) pg payload pad issuers original
    originalParsed verifier parsed encodeNonce read selected GT HT valid schemaWidth secret outsideShake signedIndex
    enrollment.issuedLimbs pre wallet [] (Function.update (fun _ => none) seed (some digest))
    (fun d k n table sh o l known => point d k n table sh o l (known seed digest (by simp)))
    (fun d k n table sh o l m known => sound d k n table sh o l m (known seed digest (by simp)))
  refine ⟨footprint, fun keys incl => ?_⟩
  intro g recoveryError publicError
  let draw := $ᵗ (↥keys → BindingDigest)
  let game := fun x : ↥keys → BindingDigest =>
    let outside := Function.update (bbsOutsideBytes x) seed digest
    let d := bbsScalarView (toFieldWord (fixedExpand outside payload issuerDomainTag))
    registeredEnrollmentGames (profile := profile) pg (verifier d) (parsed d) encodeNonce GT HT valid schemaWidth
      outside secret outsideShake enrollment signedIndex (pre d) P [] T U V sg
  let kept := draw >>= fun x => (game x).kept
  have recovery := provisioned_enrolled_kept_le_recovery (profile := profile) pg payload keys issuers verifier parsed
    encodeNonce fits GT HT valid schemaWidth secret nonzero outsideShake enrollment signedIndex pre P fallback s T U V
    (fun st n => padWallet_sign pad _ (signBudget st n)) framed sg (fun x => Function.update (bbsOutsideBytes x) seed digest)
  have groupLoss (a b c v h : ℝ≥0∞) : (a + v) + (b + c) + h = a + b + c + (v + h) := by ac_rfl
  have keepLe : adv kept ≤ g.named.recovery recoveryError := by
    change adv kept ≤ (adv g.named.strong + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv g.named.tomRelation + adv g.named.deviceRelation) + adv g.hashBad at recovery
    rw [groupLoss] at recovery
    exact recovery
  have cap := probability_clip keepLe
  have rate := ENNReal.toReal_mono (prEvent_ne_top _) included
  have lift := authentication_bound_of_event_le ENNReal.toReal_nonneg rate
    (by positivity : 0 ≤ ((qG+1 : Nat) : ℝ)) (by positivity) (bound keys incl)
  have regroup (a b c d : ℝ) : a + b + c + d = a + (b + c + d) := by ac_rfl
  have h : p^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((adv kept).toReal + (adv g.named.issuerForge).toReal + (adv g.named.issuerKey).toReal +
       (adv g.named.bbsRelation).toReal + publicError + p / (2^128 : Nat)) := lift
  rw [regroup (adv kept).toReal (adv g.named.issuerForge).toReal (adv g.named.issuerKey).toReal
    (adv g.named.bbsRelation).toReal] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add cap le_rfl) le_rfl) le_rfl) (by positivity))

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
