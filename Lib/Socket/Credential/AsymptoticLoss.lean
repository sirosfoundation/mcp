-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import VCVio.CryptoFoundations.Asymptotics.Negligible
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Conditions on a family of credential recovery games

All cardinalities, query bounds and advantages below vary with the
security parameter. No asymptotic conclusion follows for a fixed curve,
and no running time is inferred from a prover-execution count. -/

open Filter ENNReal
namespace Socket.Credential

/-- An elementary exponential benchmark for the two statistical terms. -/
theorem inverseTwoPow_negligible : negligible (fun n : ℕ => 1 / (2 : ℝ≥0∞) ^ n) := by
  apply (negligible_iff_superpolynomialDecay_toReal (fun n =>
    ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero n (by simp)))).mpr
  intro k
  simpa only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, mul_one_div] using
    (tendsto_pow_const_div_const_pow_of_one_lt k (r := 2) (by norm_num))

/-- The excluded answer count can itself grow exponentially. It is the
*fraction* of excluded answers that must decay. -/
theorem scaledLoss_negligible {cost excluded total : ℕ → ℕ}
    (poly : Cslib.PolynomiallyBounded cost)
    (rate : ∀ᶠ n in atTop, 0 < total n ∧ excluded n * 2^n ≤ total n) :
    negligible fun n => (cost n : ℝ≥0∞) * excluded n / total n := by
  refine negligible_of_eventuallyLE ?_ (inverseTwoPow_negligible.polynomiallyBounded_mul poly)
  filter_upwards [rate] with n hn
  rw [div_eq_mul_inv, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero _ (by simp)))
    (.inl (ENNReal.pow_ne_top (by simp)))).mpr
  rw [← ENNReal.mul_div_right_comm]
  apply (ENNReal.div_le_iff (by exact_mod_cast hn.1.ne') (ENNReal.natCast_ne_top _)).mpr
  rw [one_mul]
  exact_mod_cast hn.2

/-- A polynomially growing family needs a *uniform* negligible envelope
on all live slots. Merely fixing a slot before taking a limit is weaker. -/
theorem slotSum_negligible {count : ℕ → ℕ} {a : (n : ℕ) → Fin (count n) → ℝ≥0∞}
    {env : ℕ → ℝ≥0∞} (poly : Cslib.PolynomiallyBounded count) (small : negligible env)
    (uniform : ∀ᶠ n in atTop, ∀ i, a n i ≤ env n) :
    negligible fun n => ∑ i, a n i := by
  refine negligible_of_eventuallyLE ?_ (small.polynomiallyBounded_mul poly)
  filter_upwards [uniform] with n hn
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hn i)

/-- Apply a pointwise pair recovery or unforgeability bound for every n.
The weights can be q₁ times the sum of nonce multiplicities, and d times
the length of the phase-two query list after decoration. B is for those
particular reduction experiments, with their own resource hypotheses. -/
theorem pairLoss_negligible {failure B : ℕ → ℝ≥0∞}
    {pre post nonceCount incompatible answerCount : ℕ → ℕ}
    (loss : ∀ᶠ n in atTop, failure n ≤
      (pre n : ℝ≥0∞) / nonceCount n +
      (post n : ℝ≥0∞) * incompatible n / answerCount n + B n)
    (prePoly : Cslib.PolynomiallyBounded pre)
    (postPoly : Cslib.PolynomiallyBounded post)
    (nonce : ∀ᶠ n in atTop, 2^n ≤ nonceCount n)
    (answer : ∀ᶠ n in atTop, 0 < answerCount n ∧ incompatible n * 2^n ≤ answerCount n)
    (reductions : negligible B) : negligible failure := by
  have a : negligible fun n => (pre n : ℝ≥0∞) / nonceCount n := by
    refine negligible_of_eventuallyLE ?_ (inverseTwoPow_negligible.polynomiallyBounded_mul prePoly)
    filter_upwards [nonce] with n hn
    rw [one_div, ← div_eq_mul_inv]
    exact ENNReal.div_le_div_left (by exact_mod_cast hn) _
  exact negligible_of_eventuallyLE loss
    (negligible_add (negligible_add a (scaledLoss_negligible postPoly answer)) reductions)

end Socket.Credential
