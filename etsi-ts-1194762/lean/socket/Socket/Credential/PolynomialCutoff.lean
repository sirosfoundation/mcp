-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import VCVio.CryptoFoundations.Asymptotics.Negligible

/-! # What a run-count cutoff proves

A single polynomial cap gives an inverse-polynomial Markov allowance.
A reduction can instead use a different cap for each target degree.
The final lemma assumes security of the corresponding family of capped
experiments. It does not construct one strict polynomial-time extractor. -/

open Filter ENNReal
open scoped Topology
namespace Socket.Credential

/-- Q bounds the expected number of complete runs, including the original. -/
def runBudget (Q : ℕ → ℕ) (d n : ℕ) : ℕ := Q n * (n + 1)^d

theorem runBudget_poly {Q : ℕ → ℕ} (h : Cslib.PolynomiallyBounded Q) (d : ℕ) :
    Cslib.PolynomiallyBounded (runBudget Q d) := by
  obtain ⟨c, k, hk⟩ := Cslib.polynomiallyBounded_iff_le.mp h
  refine Cslib.polynomiallyBounded_iff_le.mpr ⟨c, k+d, fun n => ?_⟩
  rw [pow_add, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (hk n)

theorem runBudget_pos {Q : ℕ → ℕ} (h : ∀ n, 0 < Q n) (d n : ℕ) :
    0 < runBudget Q d n :=
  Nat.mul_pos (h n) (pow_pos (Nat.succ_pos n) d)

theorem runBudget_allowance {Q : ℕ → ℕ} (h : ∀ n, 0 < Q n) (d n : ℕ) :
    (Q n : ℝ≥0∞) / runBudget Q d n = 1 / ((n : ℝ≥0∞) + 1)^d := by
  have nz : (Q n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (h n).ne'
  simp only [runBudget, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [div_eq_mul_inv, ENNReal.mul_inv (.inl nz) (.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, ENNReal.mul_inv_cancel nz (ENNReal.natCast_ne_top _), div_eq_mul_inv]

/-- This lower bound concerns the *allowance*, not the actual tail.
No single eventually positive polynomial cap makes Q/T negligible
when the run-count bound Q is at least one. -/
theorem markovAllowance_not_negligible {Q T : ℕ → ℕ}
    (hQ : ∀ᶠ n in atTop, 0 < Q n) (hT : ∀ᶠ n in atTop, 0 < T n)
    (poly : Cslib.PolynomiallyBounded T) :
    ¬ negligible (fun n => (Q n : ℝ≥0∞) / T n) := by
  intro small
  have bad : negligible (fun _ => 1) := by
    refine negligible_of_eventuallyLE ?_ (small.polynomiallyBounded_mul poly)
    filter_upwards [hQ, hT] with n q t
    rw [ENNReal.mul_div_cancel (by exact_mod_cast t.ne') (ENNReal.natCast_ne_top _)]
    exact_mod_cast Nat.succ_le_of_lt q
  have lim : Tendsto (fun _ : ℕ => (1 : ℝ≥0∞)) atTop (𝓝 0) := by simpa using bad 0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds lim)

private theorem degree_allowance {Q : ℕ → ℕ} (h : ∀ n, 0 < Q n) (k n : ℕ) :
    (n : ℝ≥0∞)^k * ((Q n : ℝ≥0∞) / runBudget Q (k+1) n) ≤ (n : ℝ≥0∞)⁻¹ := by
  rw [runBudget_allowance h, one_div, ← div_eq_mul_inv, ← one_div (n : ℝ≥0∞)]
  apply (ENNReal.le_div_iff_mul_le (.inr one_ne_zero) (.inr ENNReal.one_ne_top)).mpr
  rw [← ENNReal.mul_div_right_comm, ← pow_succ]
  apply (ENNReal.div_le_iff (pow_ne_zero _ (by simp))
    (ENNReal.pow_ne_top (by simp))).mpr
  rw [one_mul]
  exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ n) (k+1)

/-- If every positive polynomially capped reduction has negligible
advantage, the uncapped reduction does too, provided that the coupling
is for the same winning event and the expected count bound is polynomial.
For degree k we use a new cap Q(n)(n+1)^(k+1). -/
theorem negligible_of_polynomial_cutoffs {uncapped : ℕ → ℝ≥0∞}
    {capped : ℕ → ℕ → ℝ≥0∞} {Q : ℕ → ℕ}
    (h : ∀ n, 0 < Q n) (poly : Cslib.PolynomiallyBounded Q)
    (coupled : ∀ n t, 0 < t → uncapped n ≤ capped n t + (Q n : ℝ≥0∞) / t)
    (secure : ∀ T : ℕ → ℕ, (∀ n, 0 < T n) → Cslib.PolynomiallyBounded T →
      negligible (fun n => capped n (T n))) :
    negligible uncapped := by
  intro k
  have small := secure _ (runBudget_pos h (k+1)) (runBudget_poly poly (k+1))
  have upper := (small k).add ENNReal.tendsto_inv_nat_nhds_zero
  rw [add_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => zero_le) (fun n => ?_)
  refine (mul_le_mul' le_rfl (coupled n _ (runBudget_pos h (k+1) n))).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (degree_allowance h k n)

end Socket.Credential
