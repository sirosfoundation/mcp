-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyCost

/-! A finite dyadic cap on the missed-sample allowance. The estimate
counts calls to the individual sampler, including unsuccessful guesses.
It is independent of the cost of each such call. -/

namespace DeviceBinding.SharpDate.Privacy.Supplied
open ENNReal
set_option maxHeartbeats 440000

private theorem bernoulli (p : ℝ≥0∞) (n : ℕ) :
    1 + (n : ℝ≥0∞) * p ≤ (1+p)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have big : (1 : ℝ≥0∞) ≤ (1+p)^n := (le_add_right le_rfl).trans ih
    rw [pow_succ,mul_add,mul_one,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact add_le_add ih ((one_mul p).symm.le.trans (mul_le_mul' big le_rfl))

private theorem paired {p : ℝ≥0∞} (h : p ≤ 1) : (1-p)*(1+p) ≤ 1 := by
  rw [mul_add,mul_one]
  have small : (1-p)*p ≤ p := (mul_le_mul' (tsub_le_self : 1-p ≤ 1) le_rfl).trans_eq (one_mul p)
  exact (add_le_add le_rfl small).trans_eq (tsub_add_cancel_of_le h)

private theorem half (N : ℕ) (pos : 0 < N) :
    (1-(N : ℝ≥0∞)⁻¹)^N * 2 ≤ 1 := by
  have nonzero : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast pos.ne'
  have one : (1 : ℝ≥0∞) ≤ N := by exact_mod_cast pos
  have inv : (N : ℝ≥0∞)⁻¹ ≤ 1 := by
    simpa only [inv_one] using ENNReal.inv_le_inv.mpr one
  have big := bernoulli (N : ℝ≥0∞)⁻¹ N
  rw [ENNReal.mul_inv_cancel nonzero (ENNReal.natCast_ne_top _),one_add_one_eq_two] at big
  refine (mul_le_mul' le_rfl big).trans ?_
  rw [← mul_pow]
  exact (pow_le_pow_left' (paired inv) _).trans_eq (one_pow _)

theorem timeout_dyadic (m k : ℕ) :
    timeoutFee m ((m + 1)^3 * k) ≤ ((2 : ℝ≥0∞)^k)⁻¹ := by
  rw [timeoutFee,← Nat.cast_pow,← one_div ((2 : ℝ≥0∞)^k)]
  apply (ENNReal.le_div_iff_mul_le (.inr one_ne_zero) (.inr ENNReal.one_ne_top)).mpr
  rw [pow_mul,← mul_pow]
  exact (pow_le_pow_left' (half ((m+1)^3) (pow_pos (Nat.succ_pos m) _)) k).trans_eq (one_pow _)

theorem timeout_zero (m : ℕ) : timeoutFee m 0 = 1 := by simp [timeoutFee]

theorem timeout_empty (t : ℕ) : timeoutFee 0 (t+1) = 0 := by simp [timeoutFee]

end DeviceBinding.SharpDate.Privacy.Supplied
