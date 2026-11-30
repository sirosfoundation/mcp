-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Table.Success

/-!
# 3.7 The cost of the star algorithm on a table

`tableStar_cost`: the expected number of look-ups is at most `1 + m'·P`. The base look-up costs
`1`; for an accepted centre, proof `i`'s round at its position `j` costs at most `N / |goodSet|`
in expectation (`expectedCalls_roundAt_le`), and the rounds in sequence cost at most the sum
(`expectedCalls_untilFail_le`). Averaged over the uniform centre, each pair `(i, j)` contributes
at most `1` (`avg_cost_le`).
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] {P m' : ℕ}
  {α : Type} (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
  (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)

/-- The expected count after drawing the centre `c`. -/
theorem expectedCalls_cont_le
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    (c : Fin P → Chal) :
    expectedCalls (if acc c (T c) = true then
        (fun z => (z.1.map fun rs => (c, T c, rs), z.2)) <$>
          (simulateQ (coins (S := ℕ) + counted T) (untilFail (roundAt idx ver c (T c)))).run 1
      else pure (none, 1)) ≤
      1 + ∑ i, ∑ j, (if acc c (T c) = true ∧ idx i (T c) = some j then
        (Fintype.card Chal : ℝ≥0∞) / (goodSet T idx ver i j c).card else 0) := by
  by_cases hacc : acc c (T c) = true
  · simp only [hacc, ↓reduceIte]
    have hm := expectedCalls_map_output
      (fun y : Option (Fin m' → Chal × α) => y.map fun rs => (c, T c, rs))
      ((simulateQ (coins (S := ℕ) + counted T) (untilFail (roundAt idx ver c (T c)))).run 1)
    beta_reduce at hm
    rw [hm, ← Nat.zero_add 1, counted_run_add T _ 0 1, expectedCalls_shift, add_comm]
    simp only [Nat.cast_one]
    refine add_le_add le_rfl ((expectedCalls_untilFail_le T _).trans
      (Finset.sum_le_sum fun i _ => (expectedCalls_roundAt_le T idx ver c (T c) i).trans ?_))
    cases hj : idx i (T c) with
    | none => simp
    | some j =>
      have hcount := countP_pool_add_one T idx ver i j c (goodX_centre T acc idx ver hT hacc hj)
      rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [Ne.symm hj']) (by simp)]
      simp only [true_and, ↓reduceIte]
      rw [← hcount]
      simp
  · simp [hacc]

/-- **(T), cost.** -/
theorem tableStar_cost
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true) :
    expRuns (tableStar T acc idx ver) ≤ 1 + m' * P := by
  classical
  rw [expRuns_eq_expectedCalls, tableStar]
  have hm := expectedCalls_map_output
    (fun y : Option ((Fin P → Chal) × α × (Fin m' → Chal × α)) =>
      y.map fun r => (r.1, fun i => (r.2.2 i).2))
    ((simulateQ (coins (S := ℕ) + counted T) (starCore acc idx ver)).run 0)
  beta_reduce at hm
  rw [hm, run_starCore]
  let : MeasurableSpace (Fin P → Chal) := ⊤
  rw [expectedCalls_bind, lintegral_fintype]
  simp only [SampleableType.evalDist_uniformSample_singleton]
  set w := (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹
  have hw : ∑ _c : Fin P → Chal, w * 1 = 1 := by
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  calc _ ≤ ∑ c, (1 + ∑ i, ∑ j, (if acc c (T c) = true ∧ idx i (T c) = some j then
          (Fintype.card Chal : ℝ≥0∞) / (goodSet T idx ver i j c).card else 0)) * w :=
        Finset.sum_le_sum fun c _ => by gcongr; exact expectedCalls_cont_le T acc idx ver hT c
    _ = ∑ c, w * 1 + ∑ i, ∑ j, ∑ c, w * (if acc c (T c) = true ∧ idx i (T c) = some j then
          (Fintype.card Chal : ℝ≥0∞) / (goodSet T idx ver i j c).card else 0) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun c _ => by rw [one_mul, mul_one]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => mul_comm _ _
    _ ≤ 1 + ∑ _i : Fin m', ∑ _j : Fin P, (1 : ℝ≥0∞) := by
        rw [hw]
        refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
        exact avg_cost_le (fun j c => goodSet T idx ver i j c) (goodSet_update T idx ver i)
          (fun c => acc c (T c) = true ∧ idx i (T c) = some j) j
          fun c hc => by simp [goodSet, goodX_centre T acc idx ver hT hc.1 hc.2]
    _ = 1 + m' * P := by simp

end Star
