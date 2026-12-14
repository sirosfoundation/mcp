-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicVisitCharge

/-! First locally accepting alternatives on a physical table. The result
keeps the original and the run count even when the search fails. The
post-test may use the original table to recompute the projected challenge. -/
open OracleComp OracleSpec ENNReal Rewinding Star Socket.FirstAccepting MeasureTheory
open scoped Classical

namespace DeviceBinding.PublicRounds
set_option maxHeartbeats 1600000

variable {W A : Type} [Fintype W] [DecidableEq W] {n m : ℕ}
    (T : (Fin n → W) → A) (acc : (Fin n → W) → A → Bool)
    (idx : Fin m → A → Option (Fin n)) (ver : Fin m → A → W → Bool)
    (compat : (Fin n → W) → Fin m → W → W → Bool)

abbrev Siblings (m : ℕ) (W A : Type) := Fin m → W × A
abbrev Result (m n : ℕ) (W A : Type) := ((Fin n → W) × A × Option (Siblings m W A)) × ℕ

noncomputable def afterRun (c : Fin n → W) : ProbComp (Option (Siblings m W A) × ℕ) :=
  if acc c (T c) = true then
    (simulateQ (coins (S := ℕ) + counted T) (untilFail (roundAt idx ver c (T c)))).run 1
  else pure (none,1)

def Matched (r : Result m n W A) : Prop :=
  ∃ rs, r.1.2.2 = some rs ∧ keep idx (compat r.1.1) (r.1.1, r.1.2.1, rs) = true

variable [SampleableType W]

noncomputable def attempt : ProbComp (Result m n W A) := do
  let c ← $ᵗ (Fin n → W)
  (fun z => ((c,T c,z.1),z.2)) <$> afterRun T acc idx ver c

theorem marginal : (fun r => (r.1.1, r.1.2.1)) <$> attempt T acc idx ver =ᵈ
    (fun c => (c,T c)) <$> ($ᵗ (Fin n → W) : ProbComp _) := by
  unfold attempt
  rw [map_bind, map_eq_bind_pure_comp]
  apply EvalDistEq.bind_right
  intro c
  rw [Functor.map_map, map_eq_bind_pure_comp]
  exact EvalDistEq.bind_const (afterRun T acc idx ver c) (pure (c,T c) : ProbComp _)

omit [SampleableType W] in
theorem sound (c : Fin n → W) {z : Option (Siblings m W A) × ℕ}
    (hz : z ∈ support (afterRun T acc idx ver c))
    (ok : Matched idx compat ((c, T c, z.1), z.2)) :
    acc c (T c) = true ∧ ∃ rs, z.1 = some rs ∧ ∀ i, ∃ j,
      idx i (T c) = some j ∧ (rs i).1 ≠ c j ∧ compat c i (c j) (rs i).1 = true ∧
      (rs i).2 = T (Function.update c j (rs i).1) ∧ idx i (rs i).2 = some j ∧ ver i (rs i).2 (rs i).1 = true := by
  obtain ⟨rs, hrs, check⟩ := ok
  change z.1 = some rs at hrs
  unfold afterRun at hz
  split at hz
  · rename_i h
    refine ⟨h,rs,hrs,fun i => ?_⟩
    obtain ⟨k,y,hy,eq⟩ := untilFail_sound T _ 1 hz rs hrs i
    obtain ⟨j,hj,hx,hT,hj',v⟩ := roundAt_sound T idx ver c (T c) i k hy eq
    refine ⟨j,hj,hx,?_,hT,hj',v⟩
    simp only [keep, List.all_eq_true, List.mem_finRange, forall_const] at check
    simpa [hj] using check i
  · simp only [support_pure,Set.mem_singleton_iff] at hz
    rw [hz] at hrs
    contradiction

theorem attempt_sound {r : Result m n W A}
    (seen : r ∈ support (attempt T acc idx ver))
    (ok : Matched idx compat r) :
    r.1.2.1 = T r.1.1 ∧ acc r.1.1 r.1.2.1 = true ∧ ∃ rs, r.1.2.2 = some rs ∧ ∀ i, ∃ j,
      idx i r.1.2.1 = some j ∧ (rs i).1 ≠ r.1.1 j ∧ compat r.1.1 i (r.1.1 j) (rs i).1 = true ∧
      (rs i).2 = T (Function.update r.1.1 j (rs i).1) ∧ idx i (rs i).2 = some j ∧ ver i (rs i).2 (rs i).1 = true := by
  rw [attempt,mem_support_bind_iff] at seen
  obtain ⟨c,_,seen⟩ := seen
  rw [support_map, Set.mem_image] at seen
  obtain ⟨z,hz,rfl⟩ := seen
  exact ⟨rfl,sound T acc idx ver compat c hz ok⟩

variable (valid : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
include valid

theorem cost {q : ℕ} (budget : ChargeBound T acc idx q) :
    expRuns (attempt T acc idx ver) ≤ 1 + (q : ℝ≥0∞) := by
  classical
  rw [expRuns_eq_expectedCalls,attempt]
  let : MeasurableSpace (Fin n → W) := ⊤
  rw [expectedCalls_bind, lintegral_fintype]
  simp only [SampleableType.evalDist_uniformSample_singleton]
  let wt := (Fintype.card (Fin n → W) : ℝ≥0∞)⁻¹
  have hw : ∑ _c : Fin n → W, wt = 1 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,wt]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  have hc (c : Fin n → W) :
      expectedCalls ((fun z => ((c,T c,z.1),z.2)) <$> afterRun T acc idx ver c) ≤
        1 + ∑ j, ∑ i, demand T acc idx ver c j i := by
    rw [Finset.sum_comm]
    have h := expectedCalls_cont_le T acc idx ver valid c
    have hm := expectedCalls_map_output (fun y : Option (Siblings m W A) => (c,T c,y))
      (afterRun T acc idx ver c)
    beta_reduce at hm
    rw [hm]
    unfold afterRun
    split_ifs at * with ha
    · have hmap := expectedCalls_map_output
        (fun y : Option (Siblings m W A) => y.map fun rs => (c,T c,rs))
        ((simulateQ (coins (S := ℕ) + counted T) (untilFail (roundAt idx ver c (T c)))).run 1)
      beta_reduce at hmap
      rw [hmap] at h
      exact h
    · simp [demand,ha]
  refine (Finset.sum_le_sum fun c _ => mul_le_mul_left (hc c) wt).trans ?_
  simp only [add_mul, one_mul, Finset.sum_add_distrib, hw]
  apply add_le_add le_rfl
  simpa only [mul_comm] using demand_le T acc idx ver valid budget

theorem failure {q ℓ : ℕ} (budget : ChargeBound T acc idx q)
    (fib : ∀ c, acc c (T c) = true → ∀ i j, idx i (T c) = some j →
      compat c i (c j) (c j) = false ∧
        (Finset.univ.filter fun w => compat c i (c j) w = false).card ≤ ℓ) :
    Pr{let r ← attempt T acc idx ver}[acc r.1.1 r.1.2.1 = true ∧ ¬ Matched idx compat r] ≤
      (q * ℓ : ℝ≥0∞) / Fintype.card W := by
  classical
  let scale := (ℓ : ℝ≥0∞) / Fintype.card W
  have factor : scale * (Fintype.card W : ℝ≥0∞) = ℓ := by
    unfold scale
    rw [div_eq_mul_inv,mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp),mul_one]
  rw [attempt, prEvent_bind_eq_sum_fintype]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton, prEvent_map]
  have point (c : Fin n → W) :
      Pr{let z ← afterRun T acc idx ver c}[acc c (T c) = true ∧ ¬ Matched idx compat ((c,T c,z.1),z.2)] ≤
        scale * ∑ j, ∑ i, demand T acc idx ver c j i := by
    by_cases ha : acc c (T c) = true
    · simp only [ha,true_and,afterRun,↓reduceIte]
      refine (centreFailure_le T acc idx ver (compat c) ℓ valid c ha
        (fun i j hj s => roundFailure_le T acc idx ver (compat c) valid ha hj (fib c ha i j hj) s)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      unfold demand
      split
      · rw [← mul_div_assoc,factor]
      · simp
    · simp [ha]
  apply (Finset.sum_le_sum fun c _ => mul_le_mul_right (point c)
    (Fintype.card (Fin n → W) : ℝ≥0∞)⁻¹).trans
  simp only [← mul_assoc, ← Finset.mul_sum]
  have charged := mul_le_mul_right (demand_le T acc idx ver valid budget) scale
  rw [← Finset.mul_sum] at charged
  exact le_trans (le_of_eq (by ac_rfl)) (charged.trans_eq (by unfold scale; rw [mul_comm,← mul_div_assoc]))

end DeviceBinding.PublicRounds
