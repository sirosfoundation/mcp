-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ProvisionedMultiEnrollmentGames
import DeviceBinding.ProvisionedEnrollmentAuthentication

/-! # Provisioned source verification with multiple enrollments

The public SHA domain expansion, actual issuance for all enrolled devices,
fresh nonce, honest target signer and original byte verifier feed one source
experiment. The authenticated selector is tested on its original BBS output.
The six games and explicit SHA collision event use the same distribution of
exterior tables and provisioned issuers.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket MultiEnrollmentPreNonce ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

variable {Id G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (registry : PresentationEnrollmentRegistry Id L cfg.bx limbs) (pg : PedGens G1)

/-- The issuer and three recovery games, and the explicit public hash event,
with the actual multi-enrollment caller at the provisioned issuer. -/
noncomputable def provisionedMultiEnrollmentTrials [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (keys : Finset ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (v : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (v d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128)
    (pre : ∀ d, Pre (Id := Id) (G1 := G1) (L := L) (State := State) (issuers d).PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (T U V : Nat)
    (sg : SigGens G1 L) (seed : Option (ProvisionedEnrollmentSeed limbs cfg.reps)) : ProvisionedEnrollmentTrials :=
  let draw := $ᵗ (↥keys → BindingDigest)
  let outside := fun x : ↥keys → BindingDigest => ProvisionedEnrollmentSeed.exterior seed (bbsOutsideBytes x)
  let domain := fun x => bbsScalarView (toFieldWord (fixedExpand (outside x) payload issuerDomainTag))
  let recovery := fun x => routedRecoveryGamesAtExterior (profile := profile) pg (v (domain x)) (parsed (domain x))
    encodeNonce GT HT valid schemaWidth (outside x) secret outsideShake (Fin.elim0 : Fin 0 → Fin L) []
    (multiEnrollmentCaller registry (issuers (domain x)) (pre (domain x))) wallet fallback T U V
  let bbs := fun x => provisionedMultiEnrollmentGames (profile := profile) registry pg payload issuers v parsed encodeNonce
    GT HT valid schemaWidth secret outsideShake pre wallet [] T U V sg (outside x)
  ⟨⟨draw >>= fun x => (recovery x).strong,
    draw >>= fun x => (recovery x).tomRelation,
    draw >>= fun x => (recovery x).deviceRelation,
    draw >>= fun x => (bbs x).forge,
    draw >>= fun x => (bbs x).key,
    draw >>= fun x => (bbs x).relation⟩,
   draw >>= fun x => (recovery x).hashBad⟩

/-- Authentication of the actual source byte-reader. A configured registration
reply can be retained as an exterior seed across all SHA evaluations. The full
log, including credentials for other keys at the same issuer, goes to the BBS
forgery game. The recovered BBS vector must carry the original accepted selector. -/
theorem provisioned_multiEnrollment_read_authentication [DecidableEq G1] [DecidableEq Tom]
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
    let recoveryError : ℝ≥0∞ := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + adv g.hashBad
    let publicError := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.named.recovery recoveryError)).toReal + g.named.issuer +
      publicError + p / (2^128 : Nat)) := by
  classical
  intro actual p P cost roles
  obtain ⟨footprint, law⟩ := provisioned_multiEnrollment_acceptance (profile := profile) registry pg payload fits issuers
    v parsed encodeNonce GT HT valid schemaWidth secret outsideShake pre P [] T U V sg seed
  have included := provisionedMultiEnrolledReadVerifier_le_padded (profile := profile) registry pg payload pad issuers
    original originalParsed v parsed encodeNonce read selected GT HT valid schemaWidth secret outsideShake pre wallet []
    (ProvisionedEnrollmentSeed.cache seed) point sound
  refine ⟨footprint, fun keys incl => ?_⟩
  intro g recoveryError publicError
  let ext := $ᵗ (↥keys → BindingDigest)
  let outside := fun x : ↥keys → BindingDigest => ProvisionedEnrollmentSeed.exterior seed (bbsOutsideBytes x)
  let domain := fun x => bbsScalarView (toFieldWord (fixedExpand (outside x) payload issuerDomainTag))
  let game := fun x => provisionedMultiEnrollmentGames (profile := profile) registry pg payload issuers v parsed encodeNonce
    GT HT valid schemaWidth secret outsideShake pre P [] T U V sg (outside x)
  let e := (adv (ext >>= fun x => (game x).accept)).toReal
  let kept := ext >>= fun x => (game x).kept
  have hsha st n : PFunctor.FreeM.IsChargeBound (P st n (secret • p256Generator)) clientShaCharge (qH+6) :=
    padWallet_sha pad _ (shaBudget st n)
  have hshake st n : IsQueryBoundP (P st n (secret • p256Generator)) asksShake qG :=
    padWallet_shake pad _ (shakeBudget st n)
  have quad : e^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((adv kept).toReal + (adv g.named.issuerForge).toReal + (adv g.named.issuerKey).toReal +
       (adv g.named.bbsRelation).toReal + publicError + e / (2^128 : Nat)) := by
    change e^2 ≤ _ * ((adv kept).toReal + (adv (ext >>= fun x => (game x).forge)).toReal +
      (adv (ext >>= fun x => (game x).key)).toReal + (adv (ext >>= fun x => (game x).relation)).toReal +
      publicError + e / (2^128 : Nat))
    apply EnrollmentGames.average_four_rates ext game
    intro x _
    let d := domain x
    have fixed := multiEnrollment_registered_bound (profile := profile) pg (v d) (parsed d) encodeNonce fits GT HT valid
      schemaWidth (outside x) secret outsideShake registry target separates publicKey (pre d) P [] (qH+6) qG hsha hshake
      ht hx T U hb V sg (hsg d) (domOK d) (coreDecoded d) (positions d) (checkedSelector d) (framed d)
    have drawLaw (k : (issuers d).K) :
        (fun z : (State × IssueLog registry) × Nonce => ((z.1.1, messagesLog registry z.1.2), z.2)) <$>
          MultiEnrollmentPreNonce.preNonceDraw registry (issuers d) k (pre d) =
        CanonicalFourSlot.preNonceDraw (issuers d) k (secret • p256Generator) (Fin.elim0 : Fin 0 → Fin L) []
          (multiEnrollmentCaller registry (issuers d) (pre d)) :=
      preNonceDraw_flatten_eq_standard registry (issuers d) k (secret • p256Generator) (pre d) (Nonce := Nonce)
    have gameAt : game x = routedEnrollmentGames (profile := profile) pg (v d) (parsed d) encodeNonce GT HT valid
        schemaWidth (outside x) secret outsideShake (Fin.elim0 : Fin 0 → Fin L) []
        (multiEnrollmentCaller registry (issuers d) (pre d)) P [] T U V sg := rfl
    dsimp only at fixed
    simp only [adv, ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, prEvent_ne_top _⟩, prEvent_ne_top _⟩)
      (prEvent_ne_top _), ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, prEvent_ne_top _⟩)
      (prEvent_ne_top _), ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)] at fixed
    simp only [gameAt, routedEnrollmentGames, adv, prEvent_map, decide_eq_true_eq, issuanceRun,
      ← drawLaw, bind_map_left, bind_assoc, pure_bind]
    simp only [cost, roles, publicError, selectedEnrollmentPublicError, add_assoc,
      bind_assoc, pure_bind] at fixed ⊢
    convert fixed using 1
    congr 3
    refine prEvent_bind_congr _ _ _ _ _ fun k => ?_
    refine prEvent_bind_congr _ _ _ _ _ fun z => ?_
    refine prEvent_bind_congr _ _ _ _ _ fun r => ?_
    rfl
  have recovery := provisioned_routed_kept_le_recovery (profile := profile) pg payload keys issuers v parsed encodeNonce
    fits GT HT valid schemaWidth secret nonzero outsideShake (Fin.elim0 : Fin 0 → Fin L) []
    (fun d => multiEnrollmentCaller registry (issuers d) (pre d)) P fallback s T U V
    (fun st n => padWallet_sign pad _ (signBudget st n)) framed sg outside
  have keepLe : adv kept ≤ g.named.recovery recoveryError := by
    have regroup (a b c d h : ℝ≥0∞) : (a + h) + (b + c) + d = a + b + c + (h + d) := by ac_rfl
    dsimp only at recovery
    rw [regroup] at recovery
    exact recovery
  have clip : (adv kept).toReal ≤ (min 1 (g.named.recovery recoveryError)).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)) (le_min (prEvent_le_one _) keepLe)
  have sourceLe : p ≤ e := by
    have scored := (law keys incl).prEvent_eq (· = true)
    exact ENNReal.toReal_mono (prEvent_ne_top _) (included.trans_eq scored.symm)
  have scoredBound : e^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((min 1 (g.named.recovery recoveryError)).toReal + g.named.issuer + publicError + e / (2^128 : Nat)) := by
    refine quad.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold EnrollmentTrials.issuer
    simp only [add_assoc]
    gcongr
  exact authentication_bound_of_event_le ENNReal.toReal_nonneg sourceLe
    (by positivity : 0 ≤ ((qG+1 : Nat) : ℝ))
    (by unfold EnrollmentTrials.issuer publicError selectedEnrollmentPublicError; positivity) scoredBound

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
