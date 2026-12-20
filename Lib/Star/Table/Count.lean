-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Table

/-!
# 3.4 Counting over a centre and its position

Finite sums over challenge vectors `c : Fin P → Chal`, `N = |Chal|`. A set `G j c ⊆ Chal` that
depends only on `c` off coordinate `j` (`G j (update c j y) = G j c`) is the set of good values of
position `j`.
* `sum_sum_update`: resampling coordinate `j` with every value counts each vector `N` times (the
  involution `(c, x) ↦ (update c j x, c j)`).
* `avg_fail_le`: centres whose good set at `j` is only their own value have weight at most `1/N`;
  around a fixed `c` off `j`, at most one value `x` has `G j c = {x}`.
* `avg_cost_le`: centres in `G j c` weighted by `N / |G j c|` have total weight at most `1`;
  around a fixed `c` off `j`, at most `|G j c|` values qualify, each with weight `N / |G j c|`.
These are the counting steps of Attema–Cramer–Kohl's star argument, per proof and position.
-/

open ENNReal

namespace Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] {P : ℕ}

omit [DecidableEq Chal] in
/-- **Resampling a coordinate.** -/
theorem sum_sum_update (j : Fin P) (f : (Fin P → Chal) → ℝ≥0∞) :
    ∑ c, ∑ x, f (Function.update c j x) = Fintype.card Chal * ∑ c, f c := by
  let Φ : (Fin P → Chal) × Chal → (Fin P → Chal) × Chal :=
    fun p => (Function.update p.1 j p.2, p.1 j)
  have hΦ : Function.Involutive Φ := by
    rintro ⟨c, x⟩
    simp [Φ]
  calc ∑ c, ∑ x, f (Function.update c j x) = ∑ p : (Fin P → Chal) × Chal, f (Φ p).1 := by
        rw [Fintype.sum_prod_type]
    _ = ∑ p : (Fin P → Chal) × Chal, f p.1 :=
        Equiv.sum_comp (Function.Involutive.toPerm Φ hΦ) (fun p : (Fin P → Chal) × Chal => f p.1)
    _ = ∑ c, ∑ _x : Chal, f c := by rw [Fintype.sum_prod_type]
    _ = Fintype.card Chal * ∑ c, f c := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

variable (G : Fin P → (Fin P → Chal) → Finset Chal)
  (hG : ∀ j c y, G j (Function.update c j y) = G j c)
include hG

omit [DecidableEq Chal] in
theorem sum_fail_le (B : (Fin P → Chal) → Prop) [DecidablePred B] (j : Fin P)
    (hB : ∀ c, B c → G j c = {c j}) :
    (Fintype.card Chal : ℝ≥0∞) * ∑ c, (if B c then 1 else 0) ≤ ∑ _c : Fin P → Chal, 1 := by
  rw [← sum_sum_update j]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.sum_boole]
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

theorem sum_cost_le (J : (Fin P → Chal) → Prop) [DecidablePred J] (j : Fin P)
    (hJ : ∀ c, J c → c j ∈ G j c) :
    (Fintype.card Chal : ℝ≥0∞) *
        ∑ c, (if J c then (Fintype.card Chal : ℝ≥0∞) / (G j c).card else 0) ≤
      ∑ _c : Fin P → Chal, (Fintype.card Chal : ℝ≥0∞) := by
  rw [← sum_sum_update j]
  refine Finset.sum_le_sum fun c _ => ?_
  simp only [hG]
  calc ∑ x, (if J (Function.update c j x) then (Fintype.card Chal : ℝ≥0∞) / (G j c).card else 0)
      ≤ ∑ x, (if x ∈ G j c then (Fintype.card Chal : ℝ≥0∞) / (G j c).card else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : J (Function.update c j x)
        · have := hJ _ hx
          rw [hG, Function.update_self] at this
          simp [hx, this]
        · simp [hx]
    _ = (G j c).card * ((Fintype.card Chal : ℝ≥0∞) / (G j c).card) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        simp
    _ ≤ Fintype.card Chal := ENNReal.mul_div_le

omit hG [DecidableEq Chal] in
/-- From a bound on `N` times a sum to the average. -/
theorem avg_le_of_mul_le [Nonempty Chal] (S M : ℝ≥0∞) (h : (Fintype.card Chal : ℝ≥0∞) * S ≤ M) :
    S ≤ M / Fintype.card Chal := by
  have hN : (Fintype.card Chal : ℝ≥0∞) ≠ 0 := by simp
  rw [ENNReal.le_div_iff_mul_le (Or.inl hN) (Or.inl (by simp)), mul_comm]
  exact h

omit [DecidableEq Chal] in
/-- **Failure weight.** -/
theorem avg_fail_le [Nonempty Chal] (B : (Fin P → Chal) → Prop) [DecidablePred B] (j : Fin P)
    (hB : ∀ c, B c → G j c = {c j}) :
    ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ * (if B c then 1 else 0) ≤
      (Fintype.card Chal : ℝ≥0∞)⁻¹ := by
  have h := avg_le_of_mul_le _ _ (sum_fail_le G hG B j hB)
  rw [← Finset.mul_sum]
  have hM : (∑ _c : Fin P → Chal, (1 : ℝ≥0∞)) = Fintype.card (Fin P → Chal) := by simp
  rw [hM] at h
  calc _ ≤ (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ *
        ((Fintype.card (Fin P → Chal) : ℝ≥0∞) / Fintype.card Chal) := by gcongr
    _ = (Fintype.card Chal : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.div_eq_inv_mul, mul_comm _ (Fintype.card (Fin P → Chal) : ℝ≥0∞), ← mul_assoc,
          ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- **Cost weight.** -/
theorem avg_cost_le [Nonempty Chal] (J : (Fin P → Chal) → Prop) [DecidablePred J] (j : Fin P)
    (hJ : ∀ c, J c → c j ∈ G j c) :
    ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ *
        (if J c then (Fintype.card Chal : ℝ≥0∞) / (G j c).card else 0) ≤ 1 := by
  have h := avg_le_of_mul_le _ _ (sum_cost_le G hG J j hJ)
  rw [← Finset.mul_sum]
  have hM : (∑ _c : Fin P → Chal, (Fintype.card Chal : ℝ≥0∞)) =
      Fintype.card (Fin P → Chal) * Fintype.card Chal := by simp
  rw [hM, ENNReal.mul_div_cancel_right (by simp) (by simp)] at h
  calc _ ≤ (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ * (Fintype.card (Fin P → Chal)) := by gcongr
    _ = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)

end Star
