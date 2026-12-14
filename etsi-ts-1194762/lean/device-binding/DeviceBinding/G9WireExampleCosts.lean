-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9WireCosts

/-! # Example budgets for the physical extraction loss

The query bound includes verification. The two thresholds are accounting
parameters of the bound, independent of the program and its stopping rule.
These inequalities concern the extraction error term alone. -/

namespace DeviceBinding.Occupancy

open ENNReal SharedShaXmd SharedShaReplay SharedShaReplay.FourEntry.PublicFour
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.AuxiliaryCommon
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

private theorem cutoff_bound (cfg : DeviceConfig) (limbs : cfg.limbs ≤ 65536) :
    max bbsFiberBound (limit cfg 528) ≤ 2^147 := by
  refine max_le (bbsFiberBound_le.trans (by decide)) ?_
  have roles : 2 + (if cfg.profile = .separatePA then 128 else 0) ≤ 130 := by
    split <;> decide
  exact (Nat.add_le_add (Nat.add_le_add limits_528.1 (Nat.mul_le_mul limbs limits_528.1))
    (Nat.mul_le_mul roles limits_528.2)).trans (by decide)

private theorem pivot_scaled {q Q x X : ℕ} (budget : q ≤ Q) (bound : x ≤ X) :
    pivotLoss q x * 2^256 ≤ (↑((Q+4) * X : ℕ) : ℝ≥0∞) := by
  simp only [pivotLoss,BindingDigest,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [ENNReal.div_mul_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.mul_le_mul (Nat.add_le_add_right budget 4) bound)

private theorem trial_scaled {q Q cut r : ℕ} (budget : q ≤ Q) (scale : (cut + 1) * r = 2^256) :
    trialLoss q cut * 2^256 ≤ (↑((2*Q+3)^2 * r : ℕ) : ℝ≥0∞) := by
  have eq : (2 : ℝ≥0∞)^256 = (↑(cut + 1) : ℝ≥0∞) * r := by exact_mod_cast scale.symm
  have card : (Fintype.card BindingDigest : ℝ≥0∞) = 2^256 := by
    simp only [BindingDigest,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  unfold trialLoss
  rw [eq,← mul_assoc,ENNReal.div_mul_cancel (by simp) (by simp),Nat.cast_mul]
  apply mul_le_mul_left
  rw [card,scalarBirthday,← mul_assoc _ 2,← div_eq_mul_inv,
    ENNReal.mul_div_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num))]
  have count : (2*q+3) * ((2*q+3)-1) / 2 * 2 ≤ (2*Q+3)^2 := by
    rw [pow_two]
    exact (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul (by omega) (by omega))
  exact_mod_cast count

/-- After multiplying by the SHA range size, all terms can be
bounded by integers. The factor r scales each trial denominator. -/
private theorem priced_le (cfg : DeviceConfig) (limbs : cfg.limbs ≤ 65536)
    {q Q cut r d : ℕ} (budget : q ≤ Q) (scale : (cut + 1) * r = 2^256)
    (check : ((Q+4) * 2^147 +
        ((Q+4) * (cut+1) + 3 * ((2*Q+3)^2 * r)) +
        ((Q+4) * (cut+1) + (2*Q+3)^2 * r) + 1) * 2^d ≤ 2^256) :
    physicalLoss cfg q cut cut ≤ 1 / 2^d := by
  have ord := pivot_scaled budget (cutoff_bound cfg limbs)
  have pivot := pivot_scaled budget (le_refl (cut + 1))
  have trial := trial_scaled budget scale
  have reserve : (1 / (2 : ℝ≥0∞)^256) * 2^256 ≤ 1 :=
    (ENNReal.div_mul_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num))).le
  have total := add_le_add (add_le_add (add_le_add ord
    (add_le_add pivot (mul_le_mul_right trial 3))) (add_le_add pivot trial)) reserve
  apply (ENNReal.le_div_iff_mul_le (.inl (by positivity))
    (.inl (ENNReal.pow_ne_top (by norm_num)))).mpr
  apply (ENNReal.mul_le_mul_iff_left (c := 2^256) (by positivity)
    (ENNReal.pow_ne_top (by norm_num))).mp
  rw [mul_right_comm,one_mul]
  simp only [physicalLoss,ordinaryLoss,add_mul _ _ ((2 : ℝ≥0∞)^256),mul_assoc (3 : ℝ≥0∞)]
  refine (mul_le_mul_left total _).trans ?_
  exact_mod_cast check

/-- At most 2^40 total SHA queries per execution, including verification. -/
theorem physicalLoss_40 (cfg : DeviceConfig) (limbs : cfg.limbs ≤ 65536)
    {q : ℕ} (budget : q ≤ 2^40) :
    physicalLoss cfg q (2^150 - 1) (2^150 - 1) ≤ 1 / 2^64 :=
  priced_le cfg limbs (r := 2^106) budget (by decide) (by decide)

/-- At most 2^64 total SHA queries per execution, including verification. -/
theorem physicalLoss_64 (cfg : DeviceConfig) (limbs : cfg.limbs ≤ 65536)
    {q : ℕ} (budget : q ≤ 2^64) :
    physicalLoss cfg q (2^162 - 1) (2^162 - 1) ≤ 1 / 2^28 :=
  priced_le cfg limbs (r := 2^94) budget (by decide) (by decide)

end
end DeviceBinding.Occupancy
