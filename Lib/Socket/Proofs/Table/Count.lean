-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import StarSharp.Count

/-!
# P1.3 Counting over a fibre with `ℓ` incompatible answers

The counting steps of `lean/star-sharp` (`StarSharp/Count.lean`) with compatibility. `G c` is the
set of good values of a position `j`; it depends on `c` only off `j`.
* `fibre_fail_ell`: the failing values of a fibre all lie in `G`, which has at most `ℓ` elements
  when a value fails; so at most `ℓ` values fail.
* `fibre_cost_ell`: the cost weights `N / ((|G| − ℓ) + 1)` of the good values add up to at most
  `ℓ·N` (`card_mul_div_le`).
* `avg_fail_mult_ell`, `avg_cost_mult_ell`: summed over the proofs, at most `d` of which sit at
  `j` on a fibre, and averaged over the centres: at most `d·ℓ/N` and `d·ℓ`.
-/

open ENNReal

namespace Socket

open Star

variable {Chal : Type} [Fintype Chal] {P m' : ℕ}

/-- `g·(N / ((g − ℓ) + 1)) ≤ ℓ·N` for `ℓ ≥ 1`. -/
theorem card_mul_div_le (g ℓ : ℕ) (hℓ : 1 ≤ ℓ) (N : ℝ≥0∞) :
    (g : ℝ≥0∞) * (N / ((g - ℓ : ℕ) + 1 : ℕ)) ≤ ℓ * N := by
  have hnat : g ≤ ℓ * ((g - ℓ) + 1) := by
    rcases le_or_gt g ℓ with h | h
    · calc g ≤ ℓ := h
        _ ≤ ℓ * ((g - ℓ) + 1) := Nat.le_mul_of_pos_right ℓ (Nat.succ_pos _)
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h.le
      rw [Nat.add_sub_cancel_left]
      nlinarith
  calc (g : ℝ≥0∞) * (N / ((g - ℓ : ℕ) + 1 : ℕ))
      ≤ (ℓ * ((g - ℓ : ℕ) + 1 : ℕ) : ℝ≥0∞) * (N / ((g - ℓ : ℕ) + 1 : ℕ)) := by
        gcongr
        exact_mod_cast hnat
    _ = ℓ * (((g - ℓ : ℕ) + 1 : ℕ) * (N / ((g - ℓ : ℕ) + 1 : ℕ))) := by rw [mul_assoc]
    _ ≤ ℓ * N := by gcongr; exact ENNReal.mul_div_le

section fibre
variable (G : (Fin P → Chal) → Finset Chal) (j : Fin P)
  (hG : ∀ c y, G (Function.update c j y) = G c) (ℓ : ℕ)
include hG

/-- **One proof, one fibre, failure**: at most `ℓ` values of the fibre fail. -/
theorem fibre_fail_ell (B : (Fin P → Chal) → Prop) [DecidablePred B]
    (hB : ∀ c, B c → c j ∈ G c ∧ (G c).card ≤ ℓ) (c : Fin P → Chal)
    [Decidable (∃ x, B (Function.update c j x))] :
    ∑ x, (if B (Function.update c j x) then (1 : ℝ≥0∞) else 0) ≤
      if ∃ x, B (Function.update c j x) then (ℓ : ℝ≥0∞) else 0 := by
  classical
  split_ifs with h
  · rw [Finset.sum_boole]
    obtain ⟨x₀, hx₀⟩ := h
    have hc := (hB _ hx₀).2
    rw [hG] at hc
    have hsub : (Finset.univ.filter fun x => B (Function.update c j x)) ⊆ G c := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have := (hB _ hx).1
      rwa [hG, Function.update_self] at this
    exact_mod_cast (Finset.card_le_card hsub).trans hc
  · simp only [not_exists] at h
    simp [h]

/-- **One proof, one fibre, cost**: the weights `N / ((|G| − ℓ) + 1)` add up to at most `ℓ·N`. -/
theorem fibre_cost_ell (hℓ : 1 ≤ ℓ) (J : (Fin P → Chal) → Prop) [DecidablePred J]
    (hJ : ∀ c, J c → c j ∈ G c) (c : Fin P → Chal)
    [Decidable (∃ x, J (Function.update c j x))] :
    ∑ x, (if J (Function.update c j x) then
        (Fintype.card Chal : ℝ≥0∞) / (((G (Function.update c j x)).card - ℓ : ℕ) + 1 : ℕ)
        else 0) ≤
      if ∃ x, J (Function.update c j x) then (ℓ : ℝ≥0∞) * Fintype.card Chal else 0 := by
  classical
  split_ifs with h
  · simp only [hG]
    calc ∑ x, (if J (Function.update c j x) then
            (Fintype.card Chal : ℝ≥0∞) / (((G c).card - ℓ : ℕ) + 1 : ℕ) else 0)
        ≤ ∑ x, (if x ∈ G c then
            (Fintype.card Chal : ℝ≥0∞) / (((G c).card - ℓ : ℕ) + 1 : ℕ) else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : J (Function.update c j x)
          · have := hJ _ hx
            rw [hG, Function.update_self] at this
            simp [hx, this]
          · simp [hx]
      _ = (G c).card * ((Fintype.card Chal : ℝ≥0∞) / (((G c).card - ℓ : ℕ) + 1 : ℕ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          simp
      _ ≤ ℓ * Fintype.card Chal := card_mul_div_le _ ℓ hℓ _
  · simp only [not_exists] at h
    simp [h]

end fibre

variable (G : Fin m' → (Fin P → Chal) → Finset Chal) (j : Fin P)
  (hG : ∀ i c y, G i (Function.update c j y) = G i c) (d ℓ : ℕ)
include hG

/-- **Failure weight, summed over the proofs**: at most `d·ℓ/N` per position. -/
theorem avg_fail_mult_ell [Nonempty Chal] (B : Fin m' → (Fin P → Chal) → Prop)
    [∀ i, DecidablePred (B i)] (hB : ∀ i c, B i c → c j ∈ G i c ∧ (G i c).card ≤ ℓ)
    (hd : ∀ c, {i | ∃ x, B i (Function.update c j x)}.ncard ≤ d) :
    ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ * ∑ i, (if B i c then 1 else 0) ≤
      (d * ℓ : ℝ≥0∞) / Fintype.card Chal := by
  classical
  have hsum : (Fintype.card Chal : ℝ≥0∞) * ∑ c, ∑ i, (if B i c then 1 else 0) ≤
      ∑ _c : Fin P → Chal, (d * ℓ : ℝ≥0∞) := by
    rw [← sum_sum_update j]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.sum_comm]
    calc ∑ i, ∑ x, (if B i (Function.update c j x) then (1 : ℝ≥0∞) else 0)
        ≤ ∑ i, (if ∃ x, B i (Function.update c j x) then (ℓ : ℝ≥0∞) else 0) :=
          Finset.sum_le_sum fun i _ => fibre_fail_ell (G i) j (hG i) ℓ (B i) (hB i) c
      _ = ((Finset.univ.filter fun i => ∃ x, B i (Function.update c j x)).card : ℝ≥0∞) * ℓ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ d * ℓ := by
          rw [card_filter_univ_eq_ncard]
          gcongr
          exact_mod_cast hd c
  have h := avg_le_of_mul_le _ _ hsum
  rw [← Finset.mul_sum]
  have hM : (∑ _c : Fin P → Chal, (d * ℓ : ℝ≥0∞)) = Fintype.card (Fin P → Chal) * (d * ℓ) := by
    simp
  rw [hM] at h
  calc _ ≤ (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ *
        ((Fintype.card (Fin P → Chal) * (d * ℓ) : ℝ≥0∞) / Fintype.card Chal) := by gcongr
    _ = (d * ℓ : ℝ≥0∞) / Fintype.card Chal := by
        rw [mul_div_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- **Cost weight, summed over the proofs**: at most `d·ℓ` per position. -/
theorem avg_cost_mult_ell [Nonempty Chal] (hℓ : 1 ≤ ℓ) (J : Fin m' → (Fin P → Chal) → Prop)
    [∀ i, DecidablePred (J i)] (hJ : ∀ i c, J i c → c j ∈ G i c)
    (hd : ∀ c, {i | ∃ x, J i (Function.update c j x)}.ncard ≤ d) :
    ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ * ∑ i, (if J i c then
        (Fintype.card Chal : ℝ≥0∞) / (((G i c).card - ℓ : ℕ) + 1 : ℕ) else 0) ≤ d * ℓ := by
  classical
  have hsum : (Fintype.card Chal : ℝ≥0∞) * ∑ c, ∑ i, (if J i c then
        (Fintype.card Chal : ℝ≥0∞) / (((G i c).card - ℓ : ℕ) + 1 : ℕ) else 0) ≤
      ∑ _c : Fin P → Chal, ((d * ℓ : ℝ≥0∞) * Fintype.card Chal) := by
    rw [← sum_sum_update j]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.sum_comm]
    calc ∑ i, ∑ x, (if J i (Function.update c j x) then (Fintype.card Chal : ℝ≥0∞) /
            (((G i (Function.update c j x)).card - ℓ : ℕ) + 1 : ℕ) else 0)
        ≤ ∑ i, (if ∃ x, J i (Function.update c j x) then
            (ℓ : ℝ≥0∞) * Fintype.card Chal else 0) :=
          Finset.sum_le_sum fun i _ => fibre_cost_ell (G i) j (hG i) ℓ hℓ (J i) (hJ i) c
      _ = ((Finset.univ.filter fun i => ∃ x, J i (Function.update c j x)).card : ℝ≥0∞) *
            (ℓ * Fintype.card Chal) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ d * (ℓ * Fintype.card Chal) := by
          rw [card_filter_univ_eq_ncard]
          gcongr
          exact_mod_cast hd c
      _ = d * ℓ * Fintype.card Chal := by rw [mul_assoc]
  have h := avg_le_of_mul_le _ _ hsum
  rw [← Finset.mul_sum]
  have hM : (∑ _c : Fin P → Chal, ((d * ℓ : ℝ≥0∞) * Fintype.card Chal)) =
      Fintype.card (Fin P → Chal) * (d * ℓ) * Fintype.card Chal := by simp [mul_assoc]
  rw [hM, ENNReal.mul_div_cancel_right (by simp) (by simp)] at h
  calc _ ≤ (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ * (Fintype.card (Fin P → Chal) * (d * ℓ)) := by
        gcongr
    _ = d * ℓ := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

end Socket
