-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SMPrivacy

/-! # The shared-bit link and scalar-multiplication body at a fixed challenge -/

namespace DeviceBinding.LinkSMPrivacy

open OracleComp OracleSpec ENNReal MeasureTheory

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {Tom : Type} [AddCommGroup Tom] [Module TomScalar Tom]

private abbrev Blinders := TomScalar × TomScalar

/-- The linked point commitments, PA link, and 128 scalar-multiplication transcripts. -/
structure Transcript (Tom : Type) where
  C_W : Tom × Tom
  link : PointAdditionPrivacy.Transcript Tom
  rounds : List (SMPrivacy.Transcript Tom)

private def commit (GT HT : Tom) (P : P256Point) (r : Blinders) : Tom × Tom :=
  tomCommitPoint GT HT (p256Coordinates P) r

private def hashCommit (GT HT : Tom) (h : P256Scalar) (K : P256Point) : Tom × Tom :=
  commit GT HT (deviceH p256_order_annihilates h K) (0, 0)

private def run {limbs reps bc : Nat} (C_W : Tom × Tom)
    (link : ProbComp (PointAdditionPrivacy.Transcript Tom)) (words : ChallengeWords .sharedBit limbs reps bc)
    (round : Bool → ProbComp (SMPrivacy.Transcript Tom)) : ProbComp (Transcript Tom) := do
  let pa ← link
  let rounds ← (List.ofFn words.smBit).mapM round
  pure ⟨C_W, pa, rounds⟩

/-- The exact link and round response distributions after signing, with the
same independently blinded `C_W` used by the link and all 128 rounds. -/
noncomputable def real {limbs reps bc : Nat} (GT HT : Tom) (C_Q : Tom × Tom) (Q W K : P256Point)
    (h zeta : P256Scalar) (rQ : Blinders) (words : ChallengeWords .sharedBit limbs reps bc) :
    ProbComp (Transcript Tom) := do
  let rW ← $ᵗ Blinders
  let C_W := commit GT HT W rW
  let o := smExpectedOpenings (p256Coordinates Q) (p256Coordinates (deviceH p256_order_annihilates h K))
    (p256Coordinates W) rQ (0, 0) rW
  run C_W (PointAdditionPrivacy.real GT HT (linkCommitments C_Q (hashCommit GT HT h K) C_W) o
    (fieldChallenge words.link : TomScalar)) words (SMPrivacy.real GT HT K W C_W zeta rW)

/-- Common first messages and held response functions for the whole link and
all scalar-multiplication rounds. This state is private to the prover. -/
structure Prepared (Tom : Type) where
  C_W : Tom × Tom
  link : PointAdditionPrivacy.Prepared Tom
  rounds : List (SMPrivacy.Prepared Tom)

/-- Sample the shared `C_W`, the link and all 128 rounds before seeing
any of the verifier's challenge words. -/
noncomputable def prepare (GT HT : Tom) (C_Q : Tom × Tom) (Q W K : P256Point)
    (h zeta : P256Scalar) (rQ : Blinders) : ProbComp (Prepared Tom) := do
  let rW ← $ᵗ Blinders
  let C_W := commit GT HT W rW
  let o := smExpectedOpenings (p256Coordinates Q) (p256Coordinates (deviceH p256_order_annihilates h K))
    (p256Coordinates W) rQ (0, 0) rW
  let link ← PointAdditionPrivacy.prepare GT HT (linkCommitments C_Q (hashCommit GT HT h K) C_W) o
  let rounds ← (List.replicate 128 ()).mapM fun _ => SMPrivacy.prepare GT HT K W C_W zeta rW
  pure ⟨C_W, link, rounds⟩

/-- Release the chosen link and round response vector without resampling
any shared first messages. -/
def finalize {limbs reps bc : Nat} (words : ChallengeWords .sharedBit limbs reps bc) (p : Prepared Tom) :
    Transcript Tom :=
  ⟨p.C_W, PointAdditionPrivacy.finalize (fieldChallenge words.link : TomScalar) p.link,
    (List.ofFn words.smBit).zipWith SMPrivacy.finalize p.rounds⟩

private theorem prepareRounds_finalize (GT HT : Tom) {K W : P256Point} (C_W : Tom × Tom)
    (zeta : P256Scalar) (rW : Blinders) (bits : List Bool) (hW : W = zeta • K) :
    (fun p => bits.zipWith SMPrivacy.finalize p) <$>
        ((List.replicate bits.length ()).mapM fun _ => SMPrivacy.prepare GT HT K W C_W zeta rW) =ᵈ
      bits.mapM (SMPrivacy.real GT HT K W C_W zeta rW) := by
  induction bits with
  | nil => simp
  | cons bit tail ih =>
    simp only [List.length_cons, List.replicate_succ, List.mapM_cons, map_bind, bind_pure_comp]
    have he := (SMPrivacy.prepare_finalize GT HT C_W zeta rW bit hW).bind_left
      (fun a => (a :: ·) <$> tail.mapM (SMPrivacy.real GT HT K W C_W zeta rW))
    rw [bind_map_left] at he
    refine EvalDistEq.trans ?_ he
    refine EvalDistEq.rfl.bind fun ready => ?_
    simpa only [Functor.map_map, List.zipWith_cons_cons] using ih.map (SMPrivacy.finalize bit ready :: ·)

/-- The fixed-challenge real law is exactly the projection of one shared
pre-challenge preparation. -/
theorem prepare_finalize {limbs reps bc : Nat} (GT HT : Tom) (C_Q : Tom × Tom) {Q W K : P256Point}
    (h zeta : P256Scalar) (rQ : Blinders) (words : ChallengeWords .sharedBit limbs reps bc)
    (hW : W = zeta • K) :
    finalize words <$> prepare GT HT C_Q Q W K h zeta rQ =ᵈ
      real GT HT C_Q Q W K h zeta rQ words := by
  unfold prepare real
  rw [map_bind]
  refine EvalDistEq.rfl.bind fun rW => ?_
  unfold run
  simp only [map_bind, PointAdditionPrivacy.real, bind_map_left]
  refine EvalDistEq.rfl.bind fun link => ?_
  simp only [map_pure, bind_pure_comp]
  let C := commit GT HT W rW
  let tag (rs : List (SMPrivacy.Transcript Tom)) : Transcript Tom :=
    ⟨C, PointAdditionPrivacy.finalize (fieldChallenge words.link : TomScalar) link, rs⟩
  have he := (prepareRounds_finalize GT HT C zeta rW (List.ofFn words.smBit) hW).map tag
  rw [List.length_ofFn, Functor.map_map] at he
  exact he

private noncomputable def simAt {limbs reps bc : Nat} (GT HT : Tom) (C_Q : Tom × Tom)
    (K : P256Point) (h : P256Scalar) (words : ChallengeWords .sharedBit limbs reps bc) (C_W : Tom × Tom) :
    ProbComp (Transcript Tom) :=
  run C_W (PointAdditionPrivacy.sim GT HT (linkCommitments C_Q (hashCommit GT HT h K) C_W)
    (fieldChallenge words.link : TomScalar)) words (SMPrivacy.sim GT HT K C_W)

/-- A public simulator chooses a single fresh pair of blinded commitments
and shares it with the simulated link and every simulated round. -/
noncomputable def sim {limbs reps bc : Nat} (GT HT : Tom) (C_Q : Tom × Tom) (K : P256Point)
    (h : P256Scalar) (words : ChallengeWords .sharedBit limbs reps bc) : ProbComp (Transcript Tom) := do
  let r ← $ᵗ Blinders
  simAt GT HT C_Q K h words (r.1 • HT, r.2 • HT)

/-- Although both bodies share `C_W`, the link has exact simulation and the
rounds incur only their fixed-challenge scalar-distribution bound. -/
theorem real_sim_tv {limbs reps bc : Nat} (GT HT : Tom) (C_Q : Tom × Tom) {Q W K : P256Point}
    {h zeta : P256Scalar} (rQ : Blinders) (words : ChallengeWords .sharedBit limbs reps bc)
    (hQ : Q ≠ 0) (hK : K ≠ 0) (hH : deviceH p256_order_annihilates h K ≠ 0)
    (hChord : (p256Coordinates Q).1 ≠ (p256Coordinates (deviceH p256_order_annihilates h K)).1)
    (hW : Q + deviceH p256_order_annihilates h K = W) (hz : zeta ≠ 0) (hzW : W = zeta • K)
    (hCQ : C_Q = commit GT HT Q rQ) (hspan : ∃ t : TomScalar, GT = t • HT) :
    letI : MeasurableSpace (Transcript Tom) := ⊤
    measureETVDist (real GT HT C_Q Q W K h zeta rQ words) (sim GT HT C_Q K h words) ≤
      128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞)) := by
  let : MeasurableSpace (Transcript Tom) := ⊤
  let : MeasurableSpace (PointAdditionPrivacy.Transcript Tom) := ⊤
  let : MeasurableSpace (List (SMPrivacy.Transcript Tom)) := ⊤
  let : MeasurableSpace Blinders := ⊤
  let C (rW : Blinders) := commit GT HT W rW
  let hybrid : ProbComp (Transcript Tom) := do
    let rW ← $ᵗ Blinders
    run (C rW) (PointAdditionPrivacy.sim GT HT (linkCommitments C_Q (hashCommit GT HT h K) (C rW))
      (fieldChallenge words.link : TomScalar)) words (SMPrivacy.real GT HT K W (C rW) zeta rW)
  let hybrid₂ : ProbComp (Transcript Tom) := ($ᵗ Blinders) >>= fun rW => simAt GT HT C_Q K h words (C rW)
  have he : real GT HT C_Q Q W K h zeta rQ words =ᵈ hybrid := by
    unfold real hybrid run
    refine EvalDistEq.rfl.bind fun rW => EvalDistEq.bind ?_ (fun _ => EvalDistEq.rfl)
    apply PointAdditionPrivacy.real_sim _ _ _ _ _ _ _ hspan
    · constructor <;> simp [hCQ, hashCommit, commit, tomCommitPoint, linkCommitments, smExpectedOpenings]
    · exact hW ▸ (p256AffineChordModel.addition hQ hH hChord).2
  have hs : hybrid₂ =ᵈ sim GT HT C_Q K h words := by
    obtain ⟨g, hg⟩ := hspan
    let shift : Equiv.Perm Blinders := Equiv.addRight ((p256Coordinates W).1 * g, (p256Coordinates W).2 * g)
    have he := (SampleableType.map_uniformSample_evalDistEq_of_bijective shift.bijective).bind_left
      (fun r => simAt GT HT C_Q K h words (r.1 • HT, r.2 • HT))
    rw [bind_map_left] at he
    unfold hybrid₂ sim
    convert he using 2
    funext r
    congr 1
    change commit GT HT W r = ((r.1 + (p256Coordinates W).1 * g) • HT,
      (r.2 + (p256Coordinates W).2 * g) • HT)
    simp only [commit, tomCommitPoint, tomCommit_apply, hg, add_smul, mul_smul, Prod.mk.injEq]
    exact ⟨add_comm .., add_comm ..⟩
  rw [Socket.measureETVDist_congr he hs.symm]
  unfold hybrid hybrid₂ simAt
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete Measurable.of_discrete
    (fun _ => 128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))) (ae_of_all _ fun rW => ?_)).trans ?_
  · unfold run
    refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete Measurable.of_discrete
      (fun _ => 128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))) (ae_of_all _ fun pa => ?_)).trans ?_
    · let tag (rounds : List (SMPrivacy.Transcript Tom)) : Transcript Tom := ⟨C rW, pa, rounds⟩
      change measureETVDist (_ >>= (pure ∘ tag)) (_ >>= (pure ∘ tag)) ≤ _
      simp only [← map_eq_bind_pure_comp]
      exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans
        (SMPrivacy.sharedBitRounds_tv GT HT (C rW) rW words hK hz hzW rfl hspan)
    · rw [lintegral_const]
      exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)
  · rw [lintegral_const]
    exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

/-- The parsed signature yields precisely the link's `W` and the nonzero
`zeta = s/r` used by the scalar-multiplication prover, with the exact verifier K. -/
theorem signing_implies_link (Q : P256Point) (h : P256Scalar) (sig : Signing.Signature P256Scalar)
    (hv : SignatureValid p256XModOrder p256Generator Q h sig.1 sig.2) :
    let K := Signing.verificationPoint p256Generator Q h sig
    let zeta := sig.2 / sig.1
    zeta ≠ 0 ∧ Q + deviceH p256_order_annihilates h K = zeta • K := by
  obtain ⟨hr, hs, _, hR⟩ := hv
  let r := sig.1
  let s := sig.2
  let K := Signing.verificationPoint p256Generator Q h sig
  change (s / r) ≠ 0 ∧ Q + deviceH p256_order_annihilates h K = (s / r) • K
  refine ⟨div_ne_zero hs hr, ?_⟩
  have hrK : p256XModOrder K = r := hR
  have hr' : r ≠ 0 := hr
  have hs' : s ≠ 0 := hs
  have h1 : (s / r) * (h / s) = h / r := by field_simp [hr', hs']
  have h2 : (s / r) * (r / s) = 1 := by field_simp [hr', hs']
  change Q + (h / p256XModOrder K) • p256Generator = (s / r) • ((h / s) • p256Generator + (r / s) • Q)
  rw [hrK, smul_add, smul_smul, smul_smul, h1, h2, one_smul, add_comm]

/-- The non-batched verification equations for one shared-bit round. -/
def RoundChecks (GT HT : Tom) (K : P256Point) (C_W : Tom × Tom)
    (bit : Bool) (out : SMPrivacy.Transcript Tom) : Prop :=
  SMRoundVerify (N := P256Scalar) GT HT p256Coordinates K C_W out.1 bit.toNat (bit.toNat : TomScalar) out.2

private theorem rounds_checks {GT HT : Tom} {K : P256Point} {C_W : Tom × Tom}
    {round : Bool → ProbComp (SMPrivacy.Transcript Tom)}
    (hRound : ∀ bit out, out ∈ support (round bit) → RoundChecks GT HT K C_W bit out) (bits : List Bool)
    {rounds : List (SMPrivacy.Transcript Tom)} (ho : rounds ∈ support (bits.mapM round)) :
    List.Forall₂ (RoundChecks GT HT K C_W) bits rounds := by
  induction bits generalizing rounds with
  | nil =>
    simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at ho
    subst rounds
    exact List.Forall₂.nil
  | cons bit tail ih =>
    simp only [List.mapM_cons, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
    obtain ⟨round, hr, rest, hrest, rfl⟩ := ho
    exact List.Forall₂.cons (hRound bit round hr) (ih hrest)

/-- All honest responses use the linked point commitment sampled by this prover. -/
theorem real_verify {limbs reps bc : Nat} {GT HT : Tom} {C_Q : Tom × Tom} {Q W K : P256Point}
    {h zeta : P256Scalar} {rQ : Blinders} (words : ChallengeWords .sharedBit limbs reps bc)
    (hQ : Q ≠ 0) (hK : K ≠ 0) (hGT : GT ≠ 0) (hH : deviceH p256_order_annihilates h K ≠ 0)
    (hChord : (p256Coordinates Q).1 ≠ (p256Coordinates (deviceH p256_order_annihilates h K)).1)
    (hSum : Q + deviceH p256_order_annihilates h K = W) (hz : zeta ≠ 0) (hzW : W = zeta • K)
    (hCQ : C_Q = tomCommitPoint GT HT (p256Coordinates Q) rQ)
    (hspan : ∃ t : TomScalar, GT = t • HT) {out : Transcript Tom}
    (ho : out ∈ support (real GT HT C_Q Q W K h zeta rQ words)) :
    PAVerify GT HT (linkCommitments C_Q (hashCommit GT HT h K) out.C_W) out.link.1
      (fieldChallenge words.link : TomScalar) out.link.2 ∧
      List.Forall₂ (RoundChecks GT HT K out.C_W) (List.ofFn words.smBit) out.rounds := by
  simp only [real, run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
  obtain ⟨rW, _, link, hl, rounds, hr, rfl⟩ := ho
  refine ⟨PointAdditionPrivacy.sim_verify hGT ?_, rounds_checks (fun _ _ hRound =>
    SMPrivacy.real_verify hK hGT hz hzW rfl hspan hRound) _ hr⟩
  let o := smExpectedOpenings (p256Coordinates Q) (p256Coordinates (deviceH p256_order_annihilates h K))
    (p256Coordinates W) rQ (0, 0) rW
  let C := linkCommitments C_Q (hashCommit GT HT h K) (commit GT HT W rW)
  have hOpens : PAOpens GT HT C o := by
    constructor <;> simp [C, o, hCQ, hashCommit, commit, tomCommitPoint, linkCommitments, smExpectedOpenings]
  have hPA : PAChord o.pointA o.pointB o.pointS := by
    change PAChord (p256Coordinates Q) (p256Coordinates (deviceH p256_order_annihilates h K)) (p256Coordinates W)
    rw [← hSum]
    exact (p256AffineChordModel.addition hQ hH hChord).2
  exact support_eq_of_evalDistEq (PointAdditionPrivacy.real_sim GT HT C o _ hOpens hPA hspan) ▸ hl

/-- The simulated shared `C_W`, link response and all 128 rounds satisfy the
same PA and scalar-multiplication predicates as the mode-1 verifier. -/
theorem sim_verify {limbs reps bc : Nat} {GT HT : Tom} {C_Q : Tom × Tom} {K : P256Point}
    {h : P256Scalar} (words : ChallengeWords .sharedBit limbs reps bc) (hK : K ≠ 0) (hGT : GT ≠ 0)
    {out : Transcript Tom} (ho : out ∈ support (sim GT HT C_Q K h words)) :
    PAVerify GT HT (linkCommitments C_Q (hashCommit GT HT h K) out.C_W) out.link.1
      (fieldChallenge words.link : TomScalar) out.link.2 ∧
      List.Forall₂ (RoundChecks GT HT K out.C_W) (List.ofFn words.smBit) out.rounds := by
  simp only [sim, simAt, run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
  obtain ⟨r, _, link, hl, rounds, hr, rfl⟩ := ho
  exact ⟨PointAdditionPrivacy.sim_verify hGT hl, rounds_checks (fun _ _ => SMPrivacy.sim_verify hK hGT) _ hr⟩

end DeviceBinding.LinkSMPrivacy
