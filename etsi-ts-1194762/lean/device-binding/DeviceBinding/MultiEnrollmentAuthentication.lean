-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MultiEnrollmentReadVerifier
import DeviceBinding.LazyEnrolledAcceptance
import DeviceBinding.RandomEnrollmentRead

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal MeasureTheory

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- The six named reduction trials for one fixed target secret and exterior SHAKE function.
    Every trial runs the same multi-enrollment prelude against its issuer. -/
noncomputable def multiEnrollmentTrials {Id : Type} [DecidableEq G1] [DecidableEq Tom]
    (registry : PresentationEnrollmentRegistry Id L cfg.bx limbs)
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (keys : Finset ByteArray)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (pre : MultiEnrollmentPreNonce.Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (T U V : Nat) (sg : SigGens G1 L) : EnrollmentTrials :=
  let allIndices : Fin 0 → Fin L := Fin.elim0
  let routed := fun pk (_ : P256Point) =>
    Prod.fst <$> MultiEnrollmentPreNonce.route registry (I.dom pk) (pre pk registry.publicKey) []
  let Q := secret • p256Generator
  let Z := IssuedSearchState (↥keys → BindingDigest) I.K State Nonce L
  let setup : ProbComp Z := publicIssuedState (I := I) keys Q allIndices [] routed
  let run := fun (z : Z) => bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed
    (bbsOutsideBytes z.1) secret outsideShake wallet [] z.2.2.1.1 z.2.2.2
  let coeffs := fun (z : Z) (r : BbsRecord Out limbs cfg.reps T U V) =>
    bbsRelationVectorsAt (profile := profile) pg verifier encodeNonce GT HT valid
      schemaWidth (bbsOutsideBytes z.1) secret z.2.1 z.2.2.2 r
  let strong := fun (z : Z) => registeredStrongDraw (profile := profile) pg (verifier z.2.2.2) GT HT valid
    z.2.1 schemaWidth (encodeNonce z.2.2.2) (bbsOutsideBytes z.1) outsideShake (parsed z.2.2.2)
    (wallet z.2.2.1.1 z.2.2.2) secret fallback
  let ext := $ᵗ (↥keys → BindingDigest)
  let game := fun (x : ↥keys → BindingDigest) => routedEnrollmentGames (profile := profile) pg verifier parsed encodeNonce GT HT valid
    schemaWidth (bbsOutsideBytes x) secret outsideShake allIndices [] routed wallet [] T U V sg
  ⟨setup >>= strong,
    relExp [GT,HT] (setup >>= fun z => (fun r => (coeffs z r).1) <$> run z),
    relExp [pg.Y0,pg.Y1] (setup >>= fun z => (fun r => (coeffs z r).2) <$> run z),
    ext >>= fun x => (game x).forge,
    ext >>= fun x => (game x).key,
    ext >>= fun x => (game x).relation⟩

/-- Six-game authentication for a target selected by the original verifier,
    after actual issuance for any of the registered enrollments. The wallet,
    its target-device signing endpoint and the verifier share one lazy SHA
    oracle. The issuer games use all successful issuance vectors. -/
theorem lazy_multiEnrollment_authentication {Id : Type} [DecidableEq G1] [DecidableEq Tom]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (nonzero : secret ≠ 0) (outsideShake : ByteArray → Prefix128)
    (registry : PresentationEnrollmentRegistry Id L cfg.bx limbs) (target : Id)
    (separates : registry.Separates target) (publicKey : registry.publicKey target = secret • p256Generator)
    (pre : MultiEnrollmentPreNonce.Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ n, (verifier n).core.sg = sg)
    (domOK : ∀ n o, let v := verifier n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ n o, let v := verifier n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ k n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = registry.deviceIndex j)
    (checkedSelector : ∀ n o, let v := verifier n
      v.ok o = true → (registry.selectorIndex, registry.selector target) ∈
        v.core.disclosed ((v.scalar 0).statement o))
    (framed : ∀ k n (o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size) :
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let actual := multiEnrolledRawScore (profile := profile) registry pg verifier parsed encodeNonce GT HT valid schemaWidth
      secret outsideShake pre wallet []
    let e := (adv (Prod.fst <$> runPublic actual (fun _ => none))).toReal
    let g := multiEnrollmentTrials (profile := profile) pg verifier registry parsed encodeNonce GT HT valid schemaWidth
      keys secret outsideShake pre wallet fallback T U V sg
    let roles := Fintype.card (PARoles profile)
    let recoveryError := selectedEnrollmentRecoveryError limbs cost roles s T U V
    let publicError := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    e^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery recoveryError)).toReal + g.issuer + publicError + e / (2^128 : Nat)) := by
  classical
  intro cost
  let allIndices : Fin 0 → Fin L := Fin.elim0
  let routed := fun pk (_ : P256Point) =>
    Prod.fst <$> MultiEnrollmentPreNonce.route registry (I.dom pk) (pre pk registry.publicKey) []
  obtain ⟨gameKeys, recoveryBound⟩ := enrolled_public_kept_bound (profile := profile) pg verifier parsed encodeNonce
    indexFits GT HT valid schemaWidth secret nonzero outsideShake allIndices [] routed wallet
    fallback qH s T U V shaBudget signBudget framed
  obtain ⟨realKeys, acceptanceLaw⟩ := routed_lazy_acceptance (profile := profile) pg verifier parsed encodeNonce
    indexFits GT HT valid schemaWidth secret outsideShake allIndices [] routed wallet [] T U V sg
  refine ⟨gameKeys ∪ realKeys, fun keys incl => ?_⟩
  intro actual e g roles recoveryError publicError
  let Q := secret • p256Generator
  let Z := IssuedSearchState (↥keys → BindingDigest) I.K State Nonce L
  let setup : ProbComp Z := publicIssuedState (I := I) keys Q allIndices [] routed
  let run := fun (z : Z) => bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed
    (bbsOutsideBytes z.1) secret outsideShake wallet [] z.2.2.1.1 z.2.2.2
  let coeffs := fun (z : Z) (r : BbsRecord Out limbs cfg.reps T U V) =>
    bbsRelationVectorsAt (profile := profile) pg verifier encodeNonce GT HT valid
      schemaWidth (bbsOutsideBytes z.1) secret z.2.1 z.2.2.2 r
  let strong := fun (z : Z) => registeredStrongDraw (profile := profile) pg (verifier z.2.2.2) GT HT valid
    z.2.1 schemaWidth (encodeNonce z.2.2.2) (bbsOutsideBytes z.1) outsideShake (parsed z.2.2.2)
    (wallet z.2.2.1.1 z.2.2.2) secret fallback
  let ext := $ᵗ (↥keys → BindingDigest)
  let game := fun (x : ↥keys → BindingDigest) => routedEnrollmentGames (profile := profile) pg verifier parsed encodeNonce GT HT valid
    schemaWidth (bbsOutsideBytes x) secret outsideShake allIndices [] routed wallet [] T U V sg
  let loss := scarcityAllowance limbs cfg.reps cfg.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
    trialAllowance limbs cfg.reps (Fintype.card (PARoles profile)) ht hx T U
  let localLoss :=
    (adv (setup >>= strong) + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
    (adv (relExp [GT,HT] (setup >>= fun z => (fun r => (coeffs z r).1) <$> run z)) +
     adv (relExp [pg.Y0,pg.Y1] (setup >>= fun z => (fun r => (coeffs z r).2) <$> run z))) +
    (deviceTrialLoss limbs T U (Fintype.card (PARoles profile)) (cost+cost) +
     V * ((((4*cost+3) * ((4*cost+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)))
  have drawLaw (k : I.K) :
      (fun z : (State × MultiEnrollmentPreNonce.IssueLog registry) × Nonce =>
        ((z.1.1, MultiEnrollmentPreNonce.messagesLog registry z.1.2), z.2)) <$>
        MultiEnrollmentPreNonce.preNonceDraw registry I k pre =
      preNonceDraw I k (secret • p256Generator) allIndices [] routed :=
    MultiEnrollmentPreNonce.preNonceDraw_flatten_eq_standard registry I k Q pre (Nonce := Nonce)
  have rawEq : enrolledRawScore (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
      secret outsideShake allIndices [] routed wallet [] = actual := by
    simp only [enrolledRawScore, actual, multiEnrolledRawScore, withMultiEnrollment]
    apply bind_congr
    intro k
    rw [← drawLaw k, liftComp_map, bind_map_left]
  have acceptEq : adv (ext >>= fun x => (game x).accept) = adv (Prod.fst <$> runPublic actual (fun _ => none)) := by
    have law := (acceptanceLaw keys (Finset.subset_union_right.trans incl)).prEvent_eq (· = true)
    rwa [rawEq] at law
  have quad : (adv (ext >>= fun x => (game x).accept)).toReal^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((adv (ext >>= fun x => (game x).kept)).toReal + (adv (ext >>= fun x => (game x).forge)).toReal +
       (adv (ext >>= fun x => (game x).key)).toReal + (adv (ext >>= fun x => (game x).relation)).toReal +
       ((min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal) +
       (adv (ext >>= fun x => (game x).accept)).toReal / (2^128 : Nat)) := by
    apply EnrollmentGames.average_four_rates ext game
    intro x _
    have fixed := multiEnrollment_registered_bound (profile := profile) pg verifier parsed encodeNonce indexFits GT HT valid
      schemaWidth (bbsOutsideBytes x) secret outsideShake registry target separates publicKey pre wallet [] qH qG
      shaBudget shakeBudget ht hx T U hb V sg hsg domOK coreDecoded positions checkedSelector framed
    dsimp only at fixed
    simp only [adv, ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, prEvent_ne_top _⟩, prEvent_ne_top _⟩)
      (prEvent_ne_top _), ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, prEvent_ne_top _⟩)
      (prEvent_ne_top _), ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)] at fixed
    let cont := bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed
      (bbsOutsideBytes x) secret outsideShake wallet []
    let typedRun : ProbComp (I.K × ((State × MultiEnrollmentPreNonce.IssueLog registry) × Nonce) ×
        BbsRecord Out limbs cfg.reps T U V) := do
      let k ← I.keyGen
      let z ← MultiEnrollmentPreNonce.preNonceDraw registry I k pre (Nonce := Nonce)
      let r ← cont z.1.1 z.2
      pure (k, z, r)
    let project := fun t : I.K × ((State × MultiEnrollmentPreNonce.IssueLog registry) × Nonce) ×
        BbsRecord Out limbs cfg.reps T U V =>
      (t.1, ((t.2.1.1.1, MultiEnrollmentPreNonce.messagesLog registry t.2.1.1.2), t.2.1.2), t.2.2)
    have runLaw : issuanceRun Q allIndices [] routed cont = project <$> typedRun := by
      simp only [issuanceRun, Q, ← drawLaw, bind_map_left, map_bind, map_pure, typedRun, project]
    let scored := fun k n (r : BbsRecord Out limbs cfg.reps T U V) =>
      bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth (bbsOutsideBytes x) k n r ∧
      bbsMainAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth (bbsOutsideBytes x)
        secret k n r
    have keptProb : adv (game x).kept = Pr{let t ← typedRun}[scored t.1 t.2.1.2 t.2.2] := by
      change Pr{let b ← (fun t => decide (scored t.1 t.2.1.2 t.2.2)) <$>
        issuanceRun Q allIndices [] routed cont}[b = true] = _
      simp only [runLaw, prEvent_map, decide_eq_true_eq, project]
    rw [keptProb]
    simpa only [cost, loss, game, routedEnrollmentGames, adv, typedRun, scored, cont,
      ← drawLaw, bind_map_left, bind_assoc, pure_bind, add_assoc] using fixed
  let completeRun := (do let x ← ext
                         let r ← issuanceRun (I := I) Q allIndices [] routed
                           (bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed
                             (bbsOutsideBytes x) secret outsideShake wallet [])
                         pure (x,r))
  let check := fun z : (↥keys → BindingDigest) × I.K × ((State × List (Fin L → BLSScalar)) × Nonce) ×
      BbsRecord Out limbs cfg.reps T U V =>
    decide (bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth
          (bbsOutsideBytes z.1) z.2.1 z.2.2.1.2 z.2.2.2 ∧
        bbsMainAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
          (bbsOutsideBytes z.1) secret z.2.1 z.2.2.1.2 z.2.2.2)
  have joined : check <$> completeRun = (ext >>= fun x => (game x).kept) := by
    simp only [Q, game, routedEnrollmentGames, check, completeRun, map_eq_bind_pure_comp,
      Function.comp_def, bind_assoc, pure_bind]
  have bounded : adv (ext >>= fun x => (game x).kept) ≤ localLoss := by
    rw [← joined]
    simpa only [adv, prEvent_map, check, decide_eq_true_eq] using
      recoveryBound keys (Finset.subset_union_left.trans incl)
  have realBound := ENNReal.toReal_mono (b := min 1 localLoss)
    (lt_top_iff_ne_top.mp ((min_le_left 1 localLoss).trans_lt (by simp))) (le_min (prEvent_le_one _) bounded)
  have recoveryEq : localLoss = g.recovery recoveryError := by
    simp only [localLoss, g, multiEnrollmentTrials, EnrollmentTrials.recovery, recoveryError,
      selectedEnrollmentRecoveryError, roles]
    ac_rfl
  have issuerEq : g.issuer = (adv (ext >>= fun x => (game x).forge)).toReal +
      (adv (ext >>= fun x => (game x).key)).toReal + (adv (ext >>= fun x => (game x).relation)).toReal := rfl
  have publicEq : publicError = (min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal := rfl
  rw [acceptEq] at quad
  rw [← recoveryEq, issuerEq, publicEq]
  simp only [← add_assoc] at quad ⊢
  refine quad.trans ?_
  gcongr

/-- Transfer the six-game inequality to the original read-only verifier,
    using its actual acceptance probability in both sides of the bound. -/
theorem lazy_multiEnrollment_read_authentication {Id : Type} [DecidableEq G1] [DecidableEq Tom]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (read : I.PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (nonzero : secret ≠ 0) (outsideShake : ByteArray → Prefix128)
    (registry : PresentationEnrollmentRegistry Id L cfg.bx limbs) (target : Id)
    (separates : registry.Separates target) (publicKey : registry.publicKey target = secret • p256Generator)
    (pre : MultiEnrollmentPreNonce.Pre (Id := Id) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ n, (verifier n).core.sg = sg)
    (domOK : ∀ n o, let v := verifier n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ n o, let v := verifier n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ k n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = registry.deviceIndex j)
    (checkedSelector : ∀ n o, let v := verifier n
      v.ok o = true → (registry.selectorIndex, registry.selector target) ∈
        v.core.disclosed ((v.scalar 0).statement o))
    (framed : ∀ k n (o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (sound : ∀ k n table sh o l m,
      evalVerifierReads table sh (read (I.pk k) n o) = some m → Signing.MessageFresh l m →
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (verifier n) table sh (parsed n) o,l) = true) :
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let actual := multiEnrolledReadVerifier registry I read secret outsideShake pre wallet []
    let p := (adv (Prod.fst <$> runPublic actual (fun _ => none))).toReal
    let g := multiEnrollmentTrials (profile := profile) pg verifier registry parsed encodeNonce GT HT valid schemaWidth
      keys secret outsideShake pre wallet fallback T U V sg
    let roles := Fintype.card (PARoles profile)
    let recoveryError := selectedEnrollmentRecoveryError limbs cost roles s T U V
    let publicError := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery recoveryError)).toReal + g.issuer + publicError + p / (2^128 : Nat)) := by
  intro cost
  obtain ⟨footprint,bound⟩ := lazy_multiEnrollment_authentication (profile := profile) pg verifier parsed encodeNonce
    indexFits GT HT valid schemaWidth secret nonzero outsideShake registry target separates publicKey pre wallet fallback
    qH qG s signBudget shaBudget shakeBudget ht hx T U hb V sg hsg domOK coreDecoded positions checkedSelector framed
  refine ⟨footprint, fun keys incl => ?_⟩
  intro actual p g roles recoveryError publicError
  have included := multiEnrolledReadVerifier_le_score (profile := profile) registry pg verifier parsed encodeNonce read
    GT HT valid schemaWidth secret outsideShake pre wallet [] (fun _ => none)
    (fun k n table sh o l m _ => sound k n table sh o l m)
  have rate := ENNReal.toReal_mono (prEvent_ne_top _) included
  have nonneg : 0 ≤ (min 1 (g.recovery recoveryError)).toReal + g.issuer + publicError := by
    unfold publicError selectedEnrollmentPublicError EnrollmentTrials.issuer
    positivity
  exact authentication_bound_of_event_le ENNReal.toReal_nonneg rate (by positivity) nonneg (bound keys incl)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
