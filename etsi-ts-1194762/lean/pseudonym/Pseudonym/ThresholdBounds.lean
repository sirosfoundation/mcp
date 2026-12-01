-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Pseudonym.ThresholdPQ
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Pow

namespace Pseudonym

open Matrix

variable {F : Type*} [Field F] [Fintype F] {k t : ℕ}

private theorem fieldCard_one_lt : 1 < (Fintype.card F : ℚ) := by
  exact_mod_cast Fintype.one_lt_card (α := F)

/-- The probability of rank failure for `t ≤ k` ideal independent rows is at most `t / |F|`. -/
theorem ideal_row_rank_failure_le_rows_div (htk : t ≤ k) :
    1 - uniformProbability (fun A : Matrix (Fin t) (Fin k) F => A.rank = t) ≤
      (t : ℚ) / Fintype.card F := by
  let q : ℚ := Fintype.card F
  have hq : 1 < q := fieldCard_one_lt
  have hq₀ : 0 < q := zero_lt_one.trans hq
  calc
    _ ≤ ∑ i : Fin t, q ^ i.val / q ^ k := ideal_row_rank_failure_le htk
    _ ≤ ∑ _ : Fin t, 1 / q := by
      refine Finset.sum_le_sum fun i _ => (div_le_div_iff₀ (pow_pos hq₀ _) hq₀).mpr ?_
      rw [← pow_succ, one_mul]
      exact pow_le_pow_right₀ hq.le (i.isLt.trans_le htk)
    _ = (t : ℚ) / q := by simp [div_eq_mul_inv]

/-- An ideal square observation matrix has full rank with probability greater than
    `1 - 1 / (|F| - 1)`. -/
theorem ideal_square_full_rank_gt (k : ℕ) :
    1 - 1 / ((Fintype.card F : ℚ) - 1) <
      uniformProbability (fun A : Matrix (Fin k) (Fin k) F => A.rank = k) := by
  let q : ℚ := Fintype.card F
  have hq : 1 < q := fieldCard_one_lt
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hfailure := ideal_row_rank_failure_le (F := F) (t := k) (k := k) le_rfl
  have hgeom : (∑ i : Fin k, q ^ i.val / q ^ k) < 1 / (q - 1) := by
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range]
    apply (div_lt_div_iff₀ (pow_pos hq₀ k) (sub_pos.mpr hq)).mpr
    rw [geom_sum_mul, one_mul]
    exact sub_lt_self _ zero_lt_one
  linarith [hfailure.trans_lt hgeom]

/-- For one seed coordinate, the ideal single-row full-rank probability is `1 - 1 / |F|`. -/
theorem ideal_single_observation_full_rank_probability :
    uniformProbability (fun A : Matrix (Fin 1) (Fin 1) F => A.rank = 1) =
      1 - 1 / (Fintype.card F : ℚ) := by
  simpa [Fin.prod_univ_one] using ideal_full_row_rank_probability (F := F) (t := 1) (k := 1) le_rfl

/-- Conditioning a single-coordinate row on profile acceptance makes it full rank. -/
theorem accepted_single_observation_full_rank_probability (truth : Fin 1 → F)
    (haccept : (acceptedRowSupport truth).Nonempty) :
    uniformOnProbability (acceptedRowSupport truth)
        (fun row => (Matrix.of (fun _ : Fin 1 => row)).rank = 1) = 1 := by
  classical
  have hrank {row : Fin 1 → F} (hrow : row ∈ acceptedRowSupport truth) :
      (Matrix.of (fun _ : Fin 1 => row)).rank = 1 := by
    have hbase : row ∈ nonzeroCoordinateSupport F 1 := (Finset.mem_filter.mp hrow).1
    have hnonzero : allCoordinatesNonzero row := (Finset.mem_filter.mp hbase).2
    have hdet : (Matrix.of (fun _ : Fin 1 => row)).det ≠ 0 := by
      simpa only [Matrix.det_fin_one, Matrix.of_apply] using hnonzero 0
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hfilter : @Finset.filter _ (fun row => (Matrix.of (fun _ : Fin 1 => row)).rank = 1)
      (Classical.decPred _) (acceptedRowSupport truth) = acceptedRowSupport truth := by
    ext row
    simp only [Finset.mem_filter]
    exact ⟨And.left, fun hr => ⟨hr, hrank hr⟩⟩
  unfold uniformOnProbability
  rw [hfilter, div_self]
  exact_mod_cast (Finset.card_pos.mpr haccept).ne'

/-- Restricting the ideal seed prior to nonzero coordinates changes any event's probability
    by at most `k / |F|`. -/
theorem nonzero_seed_prior_distance_le_coordinates_div (event : (Fin k → F) → Prop) :
    |uniformOnProbability (nonzeroCoordinateSupport F k) event - uniformProbability event| ≤
      (k : ℚ) / Fintype.card F := by
  refine ((nonzero_seed_total_variation (F := F) (k := k)).1 event).trans ?_
  let q : ℚ := Fintype.card F
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have hq : 1 < q := fieldCard_one_lt
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hinv : 1 / q ≤ 1 := (div_le_one hq₀).mpr hq.le
  rw [Nat.cast_sub hcard.le, Nat.cast_one, ← div_pow, sub_div, div_self hq₀.ne']
  have hBernoulli := one_add_mul_sub_le_pow (a := 1 - 1 / q) (by linarith) k
  have he : (k : ℚ) * (1 - 1 / q - 1) = -(k / q) := by ring
  rw [he] at hBernoulli
  linarith

end Pseudonym
