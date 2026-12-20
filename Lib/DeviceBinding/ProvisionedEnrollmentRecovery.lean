-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.EnrolledPublicGames
import DeviceBinding.PublicEnrollmentQuadratic
import DeviceBinding.ProvisionedIssuerExecution

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal MeasureTheory

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The three local recovery games and the public-hash bad event before charging
it to any numerical SHA loss. -/
structure EnrollmentRecoveryGames where
  strong : ProbComp Bool
  tomRelation : ProbComp Bool
  deviceRelation : ProbComp Bool
  hashBad : ProbComp Bool

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- The issuer key and actual restricted issuance precede the nonce and the
registered replay. This draw uses one fixed exterior table, which may have
already determined the issuer model. -/
noncomputable def routedRecoveryGamesAtExterior [DecidableEq G1] [DecidableEq Tom]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (outside : ByteArray → BindingDigest)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) {issuanceWidth : Nat} (signedIndex : Fin issuanceWidth → Fin L)
    (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (T U V : Nat) :
    EnrollmentRecoveryGames := by
  classical
  let run := bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed outside
    secret outsideShake wallet []
  let records := issuanceRun (I := I) (secret • p256Generator) signedIndex issuedLimbs pre run
  let relation (z : I.K × ((State × List (Fin L → BLSScalar)) × Nonce) × BbsRecord Out limbs cfg.reps T U V) :=
    bbsRelationVectorsAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth outside secret z.1 z.2.1.2 z.2.2
  let strong : ProbComp Bool := do
    let k ← I.keyGen
    let z ← preNonceDraw I k (secret • p256Generator) signedIndex issuedLimbs pre
    registeredStrongDraw (profile := profile) pg (verifier z.2) GT HT valid
      k schemaWidth (encodeNonce z.2) outside outsideShake (parsed z.2) (wallet z.1.1 z.2) secret fallback
  exact ⟨strong, relExp [GT,HT] ((fun z => (relation z).1) <$> records),
    relExp [pg.Y0,pg.Y1] ((fun z => (relation z).2) <$> records),
    (fun z => decide (bbsHashBadAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
      outside z.1 z.2.1.2 z.2.2)) <$> records⟩

/-- The legacy recovery games use the registered single-enrollment issuance filter. -/
noncomputable abbrev enrolledRecoveryGamesAtExterior [DecidableEq G1] [DecidableEq Tom]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (outside : ByteArray → BindingDigest)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (T U V : Nat) :
    EnrollmentRecoveryGames :=
  routedRecoveryGamesAtExterior (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
    outside secret outsideShake signedIndex issuedLimbs pre wallet fallback T U V

/-- Average recovery bounds over the shared setup, preserving the constant loss. -/
theorem averageRecoveryBound {A : Type} (draw : ProbComp A)
    (first : A → ProbComp Bool) (games : A → EnrollmentRecoveryGames) (loss : ℝ≥0∞)
    (point : ∀ a, adv (first a) ≤
      (adv (games a).strong + loss) + (adv (games a).tomRelation + adv (games a).deviceRelation) + adv (games a).hashBad) :
    adv (draw >>= first) ≤
      (adv (draw >>= fun a => (games a).strong) + loss) +
      (adv (draw >>= fun a => (games a).tomRelation) + adv (draw >>= fun a => (games a).deviceRelation)) +
      adv (draw >>= fun a => (games a).hashBad) := by
  let : MeasurableSpace A := ⊤
  simp only [adv, prEvent_bind_eq_lintegral_of_discrete]
  calc
    _ ≤ ∫⁻ a, ((adv (games a).strong + loss) +
      (adv (games a).tomRelation + adv (games a).deviceRelation) + adv (games a).hashBad) ∂evalDist draw :=
      lintegral_mono point
    _ = ((∫⁻ a, adv (games a).strong ∂evalDist draw) + loss * evalDist draw Set.univ) +
      ((∫⁻ a, adv (games a).tomRelation ∂evalDist draw) + ∫⁻ a, adv (games a).deviceRelation ∂evalDist draw) +
      ∫⁻ a, adv (games a).hashBad ∂evalDist draw := by
      simp only [lintegral_add_right _ Measurable.of_discrete, lintegral_const]
    _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_of_le_one_right' (evalDist_apply_univ_le_one draw))) le_rfl) le_rfl

/-- At each fixed table the actual kept event splits into recovery on the shared
replay record or a public-hash collision. The local games use the same issuer
and post-issuance wallet state as that record. -/
theorem routed_kept_le_recovery_fixed_exterior [DecidableEq G1] [DecidableEq Tom]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (nonzero : secret ≠ 0)
    (outsideShake : ByteArray → Prefix128) {issuanceWidth : Nat}
    (signedIndex : Fin issuanceWidth → Fin L) (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (s T U V : Nat)
    (budget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (framed : ∀ k n (o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ salt m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress salt m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (sg : SigGens G1 L) :
    let g := routedRecoveryGamesAtExterior (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
      outside secret outsideShake signedIndex issuedLimbs pre wallet fallback T U V
    let games := routedEnrollmentGames (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
      outside secret outsideShake signedIndex issuedLimbs pre wallet [] T U V sg
    adv games.kept ≤ (adv g.strong + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv g.tomRelation + adv g.deviceRelation) + adv g.hashBad := by
  classical
  intro g games
  let S := (State × List (Fin L → BLSScalar)) × Nonce
  let R := BbsRecord Out limbs cfg.reps T U V
  let Q := secret • p256Generator
  let setup : ProbComp (I.K × S) := do
    let k ← I.keyGen
    let z ← preNonceDraw I k Q signedIndex issuedLimbs pre
    pure (k,z)
  let run := fun (z : I.K × S) => bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed
    outside secret outsideShake wallet [] z.2.1.1 z.2.2
  let full := issuanceRun (I := I) Q signedIndex issuedLimbs pre
    (bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed outside secret outsideShake wallet [])
  let kept := fun (z : I.K × S × R) => bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth
    outside z.1 z.2.1.2 z.2.2
  let main := fun (z : I.K × S × R) => bbsMainAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
    outside secret z.1 z.2.1.2 z.2.2
  let recover := fun (z : I.K × S × R) => bbsRecoveryAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth
    outside secret z.1 z.2.1.2 z.2.2
  let hashBad := fun (z : I.K × S × R) => bbsHashBadAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
    outside z.1 z.2.1.2 z.2.2
  let strong := fun (z : I.K × S) => registeredStrongDraw (profile := profile) pg (verifier z.2.2) GT HT valid
    z.1 schemaWidth (encodeNonce z.2.2) outside outsideShake (parsed z.2.2) (wallet z.2.1.1 z.2.2) secret fallback
  let relations := fun (z : I.K × S) => bbsRelationVectorsAt (profile := profile) (T := T) (U := U) (V := V) pg verifier encodeNonce GT HT valid
    schemaWidth outside secret z.1 z.2.2
  let tom := fun z => relExp [GT,HT] ((fun r => (relations z r).1) <$> run z)
  let bls := fun z => relExp [pg.Y0,pg.Y1] ((fun r => (relations z r).2) <$> run z)
  let hit := fun z => (fun r => decide (kept (z.1,z.2,r) ∧ recover (z.1,z.2,r))) <$> run z
  have stage (z : I.K × S) : adv (hit z) ≤ (adv (strong z) + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv (tom z) + adv (bls z)) := by
    have bound := kept_recovery_le_games (profile := profile) pg verifier parsed encodeNonce indexFits GT HT valid
      schemaWidth outside secret nonzero outsideShake z.1 z.2.2 (wallet z.2.1.1 z.2.2) fallback
      s T U V (budget _ _) (framed _ _)
    simpa only [hit, adv, prEvent_map, decide_eq_true_eq, kept, recover, run, bbsCont, strong, tom, bls,
      relations] using bound
  have counted := averageRecoveryBound setup hit (fun z => ⟨strong z, tom z, bls z, pure false⟩)
    (s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) (fun z => by
      simpa only [adv, prEvent_pure, Bool.false_eq_true, ite_false, add_zero] using stage z)
  have mainEvent : adv games.kept = Pr{let z ← full}[kept z ∧ main z] := by
    simp only [games, routedEnrollmentGames, adv, prEvent_map, decide_eq_true_eq, full, kept, main, Q]
  have badEvent : adv g.hashBad = Pr{let z ← full}[hashBad z] := by
    simp only [g, routedRecoveryGamesAtExterior, adv, prEvent_map, decide_eq_true_eq, full, hashBad, Q]
    rfl
  have hitEvent : adv (setup >>= hit) = Pr{let z ← full}[kept z ∧ recover z] := by
    let check := fun z : I.K × S × R => decide (kept z ∧ recover z)
    have law : check <$> full = setup >>= hit := by
      simp only [check, full, issuanceRun, setup, hit, run, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      rfl
    rw [← law, adv, prEvent_map]
    simp only [check, decide_eq_true_eq]
    rfl
  rw [mainEvent, badEvent]
  apply le_trans (b := Pr{let z ← full}[(kept z ∧ recover z) ∨ hashBad z])
  · apply prEvent_mono
    intro z h
    have branches : recover z ∨ hashBad z := h.2
    exact branches.elim (fun hrec => Or.inl ⟨h.1,hrec⟩) Or.inr
  · refine (prEvent_or_le full _ _).trans (add_le_add ?_ le_rfl)
    rw [← hitEvent]
    have zeroBad : adv (setup >>= fun _ => pure false) = 0 := by
      exact (EvalDistEq.bind_const _ _).prEvent_eq (· = true) |>.trans (by simp)
    change adv (setup >>= hit) ≤ (adv (setup >>= strong) + _) +
      (adv (setup >>= tom) + adv (setup >>= bls)) + adv (setup >>= fun _ => pure false) at counted
    rw [zeroBad, add_zero] at counted
    simpa only [g, routedRecoveryGamesAtExterior, strong, setup, Q,
      issuanceRun, relExp, run, tom, bls, relations, bind_assoc, pure_bind, map_bind, map_pure, bind_map_left]
      using counted

/-- Specialize recovery to the registered single-enrollment policy. -/
theorem enrolled_kept_le_recovery_fixed_exterior [DecidableEq G1] [DecidableEq Tom]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (nonzero : secret ≠ 0)
    (outsideShake : ByteArray → Prefix128) (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator))
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (s T U V : Nat)
    (budget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (framed : ∀ k n (o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ salt m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress salt m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (sg : SigGens G1 L) :
    let g := enrolledRecoveryGamesAtExterior (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
      outside secret outsideShake signedIndex enrollment.issuedLimbs pre wallet fallback T U V
    let games := registeredEnrollmentGames (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
      outside secret outsideShake enrollment signedIndex pre wallet [] T U V sg
    adv games.kept ≤ (adv g.strong + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv g.tomRelation + adv g.deviceRelation) + adv g.hashBad :=
  routed_kept_le_recovery_fixed_exterior (profile := profile) pg verifier parsed encodeNonce indexFits GT HT valid schemaWidth
    outside secret nonzero outsideShake signedIndex enrollment.issuedLimbs pre wallet fallback s T U V budget framed sg

/-- The selected recovery inequality with actual pre-nonce issuance under the
issuer provisioned from the same exterior SHA table used by the retained run.
The two public-hash alternatives remain the single explicit `hashBad` trial. -/
theorem provisioned_routed_kept_le_recovery [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (keys : Finset ByteArray)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (verify : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verify d n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (nonzero : secret ≠ 0) (outsideShake : ByteArray → Prefix128)
    {issuanceWidth : Nat} (signedIndex : Fin issuanceWidth → Fin L) (issuedLimbs : List Nat)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (s T U V : Nat)
    (budget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (framed : ∀ d k n (o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verify d n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ salt m hn, innerMessage pg (verify d n) o.1.output = deviceMessageAddress salt m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (sg : SigGens G1 L)
    (outside : (↥keys → BindingDigest) → ByteArray → BindingDigest := bbsOutsideBytes) :
    let draw := $ᵗ (↥keys → BindingDigest)
    let domain := fun x : ↥keys → BindingDigest =>
      bbsScalarView (toFieldWord (fixedExpand (outside x) payload issuerDomainTag))
    let g := fun x => routedRecoveryGamesAtExterior (profile := profile) pg (verify (domain x)) (parsed (domain x))
      encodeNonce GT HT valid schemaWidth (outside x) secret outsideShake signedIndex issuedLimbs
      (pre (domain x)) wallet fallback T U V
    let games := fun x => routedEnrollmentGames (profile := profile) pg (verify (domain x)) (parsed (domain x))
      encodeNonce GT HT valid schemaWidth (outside x) secret outsideShake signedIndex issuedLimbs (pre (domain x))
      wallet [] T U V sg
    adv (draw >>= fun x => (games x).kept) ≤
      (adv (draw >>= fun x => (g x).strong) + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv (draw >>= fun x => (g x).tomRelation) + adv (draw >>= fun x => (g x).deviceRelation)) +
      adv (draw >>= fun x => (g x).hashBad) := by
  intro draw domain g games
  refine averageRecoveryBound draw (fun x => (games x).kept) g _ fun x => ?_
  exact routed_kept_le_recovery_fixed_exterior (profile := profile) pg (verify (domain x)) (parsed (domain x))
    encodeNonce indexFits GT HT valid schemaWidth (outside x) secret nonzero outsideShake signedIndex issuedLimbs
    (pre (domain x)) wallet fallback s T U V budget (framed (domain x)) sg

/-- Specialize provisioned recovery to the registered single-enrollment policy. -/
theorem provisioned_enrolled_kept_le_recovery [DecidableEq G1] [DecidableEq Tom]
    (payload : ByteArray) (keys : Finset ByteArray)
    (issuers : Nat → Issuer BLSScalar G1 L)
    (verify : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (verify d n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (nonzero : secret ≠ 0) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ d, (issuers d).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (s T U V : Nat)
    (budget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (framed : ∀ d k n (o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verify d n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ salt m hn, innerMessage pg (verify d n) o.1.output = deviceMessageAddress salt m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (sg : SigGens G1 L)
    (outside : (↥keys → BindingDigest) → ByteArray → BindingDigest := bbsOutsideBytes) :
    let draw := $ᵗ (↥keys → BindingDigest)
    let domain := fun x : ↥keys → BindingDigest =>
      bbsScalarView (toFieldWord (fixedExpand (outside x) payload issuerDomainTag))
    let g := fun x => enrolledRecoveryGamesAtExterior (profile := profile) pg (verify (domain x)) (parsed (domain x))
      encodeNonce GT HT valid schemaWidth (outside x) secret outsideShake signedIndex enrollment.issuedLimbs
      (pre (domain x)) wallet fallback T U V
    let games := fun x => registeredEnrollmentGames (profile := profile) pg (verify (domain x)) (parsed (domain x))
      encodeNonce GT HT valid schemaWidth (outside x) secret outsideShake enrollment signedIndex (pre (domain x))
      wallet [] T U V sg
    adv (draw >>= fun x => (games x).kept) ≤
      (adv (draw >>= fun x => (g x).strong) + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv (draw >>= fun x => (g x).tomRelation) + adv (draw >>= fun x => (g x).deviceRelation)) +
      adv (draw >>= fun x => (g x).hashBad) :=
  provisioned_routed_kept_le_recovery (profile := profile) pg payload keys issuers verify parsed encodeNonce indexFits
    GT HT valid schemaWidth secret nonzero outsideShake signedIndex enrollment.issuedLimbs pre wallet fallback
    s T U V budget framed sg outside

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
