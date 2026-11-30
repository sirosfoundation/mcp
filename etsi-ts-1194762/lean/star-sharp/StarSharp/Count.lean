-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Table.Count
import Mathlib.Data.Set.Card

/-!
# S.4 Counting over a fibre, summed over the proofs (P2)

`../star`'s `avg_fail_le` and `avg_cost_le` bound one pair (proof `i`, position `j`), averaged
over all centres; summed over `i` they give `m'`. Here the sum over `i` moves inside the fibre
`{update c j x : x}` of a centre `c` (`sum_sum_update`, the involution of `Star/Table/Count.lean`):
on that fibre only the proofs of `{i | ∃ x, B i (update c j x)}` contribute, at most `d` of them.

* `fibre_fail_le`, `fibre_cost_le`: one proof `i` on one fibre. At most one value fails (its good
  set is that value alone), and the cost weights `N / |G|` of the good values add up to at most
  `N`. These are the inner steps of `sum_fail_le` and `sum_cost_le`.
* `sum_fail_mult_le`, `sum_cost_mult_le`: summed over the proofs, at most `d` resp. `d · N` per
  fibre.
* `avg_fail_mult_le`, `avg_cost_mult_le`: averaged over the centres, at most `d / N` resp. `d`.
-/

open ENNReal

namespace Star

variable {Chal : Type} [Fintype Chal] {P m' : ℕ}

/-- A filtered `univ` counts the set it describes. -/
theorem card_filter_univ_eq_ncard {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = {i | p i}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext
  simp

section fibre
variable (G : (Fin P → Chal) → Finset Chal) (j : Fin P)
  (hG : ∀ c y, G (Function.update c j y) = G c)
include hG

/-- **One proof, one fibre, failure**: at most one value of the fibre fails. -/
theorem fibre_fail_le (B : (Fin P → Chal) → Prop) [DecidablePred B]
    (hB : ∀ c, B c → G c = {c j}) (c : Fin P → Chal)
    [Decidable (∃ x, B (Function.update c j x))] :
    ∑ x, (if B (Function.update c j x) then (1 : ℝ≥0∞) else 0) ≤
      if ∃ x, B (Function.update c j x) then 1 else 0 := by
  split_ifs with h
  · rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun x => B (Function.update c j x)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have h1 := hB _ hx
      have h2 := hB _ hy
      rw [hG] at h1 h2
      simp only [Function.update_self] at h1 h2
      rw [h1] at h2
      exact Finset.singleton_injective h2
    exact_mod_cast hcard
  · simp only [not_exists] at h
    simp [h]

/-- **One proof, one fibre, cost**: the weights `N / |G|` add up to at most `N`. -/
theorem fibre_cost_le (J : (Fin P → Chal) → Prop) [DecidablePred J]
    (hJ : ∀ c, J c → c j ∈ G c) (c : Fin P → Chal)
    [Decidable (∃ x, J (Function.update c j x))] :
    ∑ x, (if J (Function.update c j x) then
        (Fintype.card Chal : ℝ≥0∞) / (G (Function.update c j x)).card else 0) ≤
      if ∃ x, J (Function.update c j x) then (Fintype.card Chal : ℝ≥0∞) else 0 := by
  classical
  split_ifs with h
  · simp only [hG]
    calc ∑ x, (if J (Function.update c j x) then (Fintype.card Chal : ℝ≥0∞) / (G c).card
          else 0)
        ≤ ∑ x, (if x ∈ G c then (Fintype.card Chal : ℝ≥0∞) / (G c).card else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : J (Function.update c j x)
          · have := hJ _ hx
            rw [hG, Function.update_self] at this
            simp [hx, this]
          · simp [hx]
      _ = (G c).card * ((Fintype.card Chal : ℝ≥0∞) / (G c).card) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          simp
      _ ≤ Fintype.card Chal := ENNReal.mul_div_le
  · simp only [not_exists] at h
    simp [h]

end fibre

variable (G : Fin m' → (Fin P → Chal) → Finset Chal) (j : Fin P)
  (hG : ∀ i c y, G i (Function.update c j y) = G i c) (d : ℕ)
include hG

/-- **Failure, summed over the proofs**: at most `d` failing pairs (proof, value) per fibre. -/
theorem sum_fail_mult_le (B : Fin m' → (Fin P → Chal) → Prop) [∀ i, DecidablePred (B i)]
    (hB : ∀ i c, B i c → G i c = {c j})
    (hd : ∀ c, {i | ∃ x, B i (Function.update c j x)}.ncard ≤ d) :
    (Fintype.card Chal : ℝ≥0∞) * ∑ c, ∑ i, (if B i c then 1 else 0) ≤
      ∑ _c : Fin P → Chal, (d : ℝ≥0∞) := by
  classical
  rw [← sum_sum_update j]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.sum_comm]
  calc ∑ i, ∑ x, (if B i (Function.update c j x) then (1 : ℝ≥0∞) else 0)
      ≤ ∑ i, (if ∃ x, B i (Function.update c j x) then (1 : ℝ≥0∞) else 0) :=
        Finset.sum_le_sum fun i _ => fibre_fail_le (G i) j (hG i) (B i) (hB i) c
    _ = ((Finset.univ.filter fun i => ∃ x, B i (Function.update c j x)).card : ℝ≥0∞) :=
        Finset.sum_boole _ _
    _ ≤ d := by
        rw [card_filter_univ_eq_ncard]
        exact_mod_cast hd c

/-- **Cost, summed over the proofs**: at most `d · N` per fibre. -/
theorem sum_cost_mult_le (J : Fin m' → (Fin P → Chal) → Prop) [∀ i, DecidablePred (J i)]
    (hJ : ∀ i c, J i c → c j ∈ G i c)
    (hd : ∀ c, {i | ∃ x, J i (Function.update c j x)}.ncard ≤ d) :
    (Fintype.card Chal : ℝ≥0∞) *
        ∑ c, ∑ i, (if J i c then (Fintype.card Chal : ℝ≥0∞) / (G i c).card else 0) ≤
      ∑ _c : Fin P → Chal, ((d : ℝ≥0∞) * Fintype.card Chal) := by
  classical
  rw [← sum_sum_update j]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.sum_comm]
  calc ∑ i, ∑ x, (if J i (Function.update c j x) then
          (Fintype.card Chal : ℝ≥0∞) / (G i (Function.update c j x)).card else 0)
      ≤ ∑ i, (if ∃ x, J i (Function.update c j x) then (Fintype.card Chal : ℝ≥0∞) else 0) :=
        Finset.sum_le_sum fun i _ => fibre_cost_le (G i) j (hG i) (J i) (hJ i) c
    _ = ((Finset.univ.filter fun i => ∃ x, J i (Function.update c j x)).card : ℝ≥0∞) *
          Fintype.card Chal := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ d * Fintype.card Chal := by
        rw [card_filter_univ_eq_ncard]
        gcongr
        exact_mod_cast hd c

/-- **Failure weight, summed over the proofs**: at most `d / N` per position. -/
theorem avg_fail_mult_le [Nonempty Chal] (B : Fin m' → (Fin P → Chal) → Prop)
    [∀ i, DecidablePred (B i)] (hB : ∀ i c, B i c → G i c = {c j})
    (hd : ∀ c, {i | ∃ x, B i (Function.update c j x)}.ncard ≤ d) :
    ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ * ∑ i, (if B i c then 1 else 0) ≤
      (d : ℝ≥0∞) / Fintype.card Chal := by
  have h := avg_le_of_mul_le _ _ (sum_fail_mult_le G j hG d B hB hd)
  rw [← Finset.mul_sum]
  have hM : (∑ _c : Fin P → Chal, (d : ℝ≥0∞)) = Fintype.card (Fin P → Chal) * d := by simp
  rw [hM] at h
  calc _ ≤ (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ *
        ((Fintype.card (Fin P → Chal) * d : ℝ≥0∞) / Fintype.card Chal) := by gcongr
    _ = (d : ℝ≥0∞) / Fintype.card Chal := by
        rw [mul_div_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- **Cost weight, summed over the proofs**: at most `d` per position. -/
theorem avg_cost_mult_le [Nonempty Chal] (J : Fin m' → (Fin P → Chal) → Prop)
    [∀ i, DecidablePred (J i)] (hJ : ∀ i c, J i c → c j ∈ G i c)
    (hd : ∀ c, {i | ∃ x, J i (Function.update c j x)}.ncard ≤ d) :
    ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ *
        ∑ i, (if J i c then (Fintype.card Chal : ℝ≥0∞) / (G i c).card else 0) ≤ d := by
  have h := avg_le_of_mul_le _ _ (sum_cost_mult_le G j hG d J hJ hd)
  rw [← Finset.mul_sum]
  have hM : (∑ _c : Fin P → Chal, ((d : ℝ≥0∞) * Fintype.card Chal)) =
      Fintype.card (Fin P → Chal) * d * Fintype.card Chal := by simp [mul_assoc]
  rw [hM, ENNReal.mul_div_cancel_right (by simp) (by simp)] at h
  calc _ ≤ (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ * (Fintype.card (Fin P → Chal) * d) := by
        gcongr
    _ = d := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

end Star
