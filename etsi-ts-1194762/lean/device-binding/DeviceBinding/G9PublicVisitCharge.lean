-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.FirstAccepting.Theorem
import StarSharp.Count

/-! Charge first-accepting rounds to physical addresses actually reached on
each table. Indexing the entire address space incurs no factor for unused
addresses. Compatibility is allowed to depend on the original table. -/
open OracleComp OracleSpec ENNReal Rewinding Star Socket.FirstAccepting MeasureTheory
open scoped Classical

namespace DeviceBinding.PublicRounds
set_option maxHeartbeats 1500000

variable {W A : Type} [Fintype W] {n m : ℕ}
    (T : (Fin n → W) → A) (acc : (Fin n → W) → A → Bool)
    (idx : Fin m → A → Option (Fin n)) (ver : Fin m → A → W → Bool)

def chosen (c : Fin n → W) (j : Fin n) (i : Fin m) :=
  acc c (T c) = true ∧ idx i (T c) = some j

/-- Count a position once per role that can select it on that line. -/
def ChargeBound (q : ℕ) : Prop :=
  ∀ c : Fin n → W, ∑ j : Fin n, {i : Fin m | ∃ w, chosen T acc idx (Function.update c j w) j i}.ncard ≤ q

noncomputable def demand (c : Fin n → W) (j : Fin n) (i : Fin m) : ℝ≥0∞ :=
  if acc c (T c) = true ∧ idx i (T c) = some j then
    (Fintype.card W : ℝ≥0∞) / (goodSet T idx ver i j c).card else 0

variable (valid : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
include valid

private theorem address (c : Fin n → W) (j : Fin n) :
    ∑ w, ∑ i, demand T acc idx ver (Function.update c j w) j i ≤
      ({i : Fin m | ∃ w, chosen T acc idx (Function.update c j w) j i}.ncard : ℝ≥0∞) *
        Fintype.card W := by
  classical
  rw [Finset.sum_comm]
  let J := fun i b => acc b (T b) = true ∧ idx i (T b) = some j
  calc _ ≤ ∑ i : Fin m, if ∃ w, J i (Function.update c j w) then (Fintype.card W : ℝ≥0∞) else 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact fibre_cost_le (fun b => goodSet T idx ver i j b) j
              (fun b w => goodSet_update T idx ver i j b w) (J i)
              (fun b hb => by simp [goodSet, goodX_centre T acc idx ver valid hb.1 hb.2]) c
       _ = _ := by
         rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_univ_eq_ncard]
         rfl

theorem demand_le [Nonempty W] {q : ℕ} (budget : ChargeBound T acc idx q) :
    ∑ c, (Fintype.card (Fin n → W) : ℝ≥0∞)⁻¹ *
      ∑ j, ∑ i, demand T acc idx ver c j i ≤ q := by
  classical
  let f := demand T acc idx ver
  have line (c : Fin n → W) : (∑ j, ∑ w, ∑ i, f (Function.update c j w) j i)
      ≤ (q : ℝ≥0∞) * Fintype.card W := by
    refine (Finset.sum_le_sum fun j _ => address T acc idx ver valid c j).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact mul_le_mul_left (by exact_mod_cast budget c) _
  have bound : (Fintype.card W : ℝ≥0∞) * ∑ c, ∑ j, ∑ i, f c j i ≤
      (Fintype.card (Fin n → W) : ℝ≥0∞) * q * Fintype.card W := by
    rw [Finset.sum_comm, Finset.mul_sum]
    calc _ = ∑ j, ∑ c, ∑ w, ∑ i, f (Function.update c j w) j i := by
                refine Finset.sum_congr rfl fun j _ => ?_
                exact (sum_sum_update j (fun c => ∑ i, f c j i)).symm
         _ ≤ _ := by
           rw [Finset.sum_comm]
           apply (Finset.sum_le_sum fun c _ => line c).trans
           simp [mul_assoc]
  have h := avg_le_of_mul_le _ _ bound
  rw [ENNReal.mul_div_cancel_right (by simp) (by simp)] at h
  rw [← Finset.mul_sum]
  exact (mul_le_mul_right h _).trans_eq (by rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp),one_mul])

end DeviceBinding.PublicRounds
