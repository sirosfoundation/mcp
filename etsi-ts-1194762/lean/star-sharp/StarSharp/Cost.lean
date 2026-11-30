-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import StarSharp.Count
import StarSharp.Statements
import Star.Table.Cost

/-!
# S.6 (T′), cost (P3)

`tableStar_cost_sharp`: under `PosMult T idx d`, the expected number of look-ups is at most
`1 + d·P`.

As in `tableStar_cost` (`Star/Table/Cost.lean`), the base look-up costs `1`, and for an accepted
centre proof `i`'s round at its position `j` costs at most `N / |goodSet|`
(`expectedCalls_cont_le`). The sum is regrouped by position: per position `j`, the sum over the
proofs of the cost weight is at most `d` (`avg_cost_mult_le`), since on each fibre
`{update c j x : x}` only the proofs that sit at `j` in some `T (update c j x)` contribute, at
most `d` of them (`PosMult`).
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] {P m' : ℕ}
  {α : Type} (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
  (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)

/-- **(T′), cost.** -/
theorem tableStar_cost_sharp
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    {d : ℕ} (hd : PosMult T idx d) :
    expRuns (tableStar T acc idx ver) ≤ 1 + d * P := by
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
    _ = ∑ c, w * 1 + ∑ j, ∑ c, w * ∑ i, (if acc c (T c) = true ∧ idx i (T c) = some j then
          (Fintype.card Chal : ℝ≥0∞) / (goodSet T idx ver i j c).card else 0) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun c _ => by rw [one_mul, mul_one]
        · calc _ = ∑ c, ∑ j, ∑ i, (if acc c (T c) = true ∧ idx i (T c) = some j then
                (Fintype.card Chal : ℝ≥0∞) / (goodSet T idx ver i j c).card else 0) * w :=
                Finset.sum_congr rfl fun c _ => Finset.sum_comm
            _ = _ := by
                rw [Finset.sum_comm (s := Finset.univ (α := Fin P → Chal))]
                exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ =>
                  Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ 1 + ∑ _j : Fin P, (d : ℝ≥0∞) := by
        rw [hw]
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
        exact avg_cost_mult_le (fun i c => goodSet T idx ver i j c) j
          (fun i c y => goodSet_update T idx ver i j c y) d
          (fun i c => acc c (T c) = true ∧ idx i (T c) = some j)
          (fun i c hc => by simp [goodSet, goodX_centre T acc idx ver hT hc.1 hc.2])
          (fun c => (Set.ncard_le_ncard fun i hi => by
            obtain ⟨x, hx⟩ := hi
            exact ⟨x, hx.2⟩).trans (hd j c))
    _ = 1 + d * P := by simp [mul_comm]

end Star
