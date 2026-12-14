-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1WalletCompleteness

/-! # A concrete retry budget for the six-row shared-bit wallet

All rates below are in units of 2⁻¹²⁸. We reserve two units for the device
signer, one for transfer selection, four for BBS/PM aborts and seventeen
for the wide BBS tape. The initial commitment preparation is separate.
-/

namespace DeviceBinding.AcceptedTranscript.G1.FourWalletRetry

open G2 ENNReal

set_option exponentiation.threshold 1024

private theorem unit_ne_top (n : Nat) : (2 ^ n : ℝ≥0∞)⁻¹ ≠ ∞ := by
  rw [ENNReal.inv_ne_top]
  exact pow_ne_zero _ (by norm_num)

noncomputable def signerTail : ℝ≥0∞ := 2 * (2 ^ 128 : ℝ≥0∞)⁻¹
noncomputable def budget : ℝ≥0∞ := 24 * (2 ^ 128 : ℝ≥0∞)⁻¹

/-- Bound the existing signer expression with a fixed, per-frame fraction
of unusable salts. The extra chord term accounts for the raw P-256 signer. -/
theorem signerTail_le {α : ℝ≥0∞} (mass : α ≤ 1 / 2) :
    (α + SignatureRetry.chordBudget * (1 - α)) ^ 128 ≤ signerTail := by
  have step : α + SignatureRetry.chordBudget * (1 - α) ≤ 257 / 512 := by
    refine (add_le_add mass (mul_le_of_le_one_right' (tsub_le_self :
      1 - α ≤ 1))).trans ?_
    unfold SignatureRetry.chordBudget
    have pos : 0 < p256Order - 5 := by decide
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, p256Order]
  refine (ENNReal.pow_le_pow_left step).trans ?_
  unfold signerTail
  apply (ENNReal.toReal_le_toReal (by finiteness) (ENNReal.mul_ne_top (by finiteness) (unit_ne_top _))).mp
  norm_num [ENNReal.toReal_div]

/-- Four limbs times two repetitions cost at most 1/16 per set. -/
theorem transfer_le :
    (((4 * 2 : Nat) : ℝ≥0∞) * transferMaskLoss ⟨128,2,112,8⟩) ^ 32 ≤ (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  unfold transferMaskLoss TransferConfig.lower TransferConfig.upper
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow]

private theorem ratio_le {a b : Nat} (hb : 0 < b) (h : a * 2 ^ 128 ≤ b) :
    (a : ℝ≥0∞) / b ≤ (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← one_div,
    div_le_div_iff₀ (by exact_mod_cast hb) (by positivity), one_mul]
  exact_mod_cast h

private theorem word_le :
    (wordModulusFibreCeiling bbsScalarOrder : ℝ≥0∞) / fieldWordCount ≤ (2 ^ 128 : ℝ≥0∞)⁻¹ :=
  ratio_le (by decide) (by decide)

/-- The G2 budget includes the first-attempt sampler replacement. It holds
for every BBS retry count. -/
theorem abort_and_sampler_le :
    bbsFirstAttemptLoss 6 6 + (pseudonymWideMaskLoss + (signerTail +
      (((4 * 2 : Nat) : ℝ≥0∞) * transferMaskLoss ⟨128,2,112,8⟩) ^ 32)) +
      bbsAttemptSamplerLoss 6 6 ≤ budget := by
  have rand : bbsRandomizerZeroLoss ≤ (2 ^ 128 : ℝ≥0∞)⁻¹ := by
    simpa only [bbsRandomizerZeroLoss, Nat.cast_ofNat] using ratio_le (a := 2) (b := blsOrder) (by decide) (by decide)
  have resp : bbsResponseZeroLoss 6 6 ≤ (2 ^ 128 : ℝ≥0∞)⁻¹ :=
    ratio_le (b := blsOrder) (a := 3 + 6 + 6) (by decide) (by decide)
  refine (add_le_add (add_le_add (add_le_add rand (add_le_add word_le resp))
    (add_le_add word_le (add_le_add le_rfl transfer_le))) le_rfl).trans_eq ?_
  unfold signerTail bbsAttemptSamplerLoss attemptScalarBudget budget
  push_cast
  ring

/-- Preparation adds six identity tests and six wide reductions.
 The full wallet's right-hand side is strictly below one. -/
theorem total_le :
    (6 : ℝ≥0∞) / blsOrder + 6 * (2 ^ 128 : ℝ≥0∞)⁻¹ + budget ≤ (2 ^ 123 : ℝ≥0∞)⁻¹ := by
  have prep : (6 : ℝ≥0∞) / blsOrder ≤ (2 ^ 128 : ℝ≥0∞)⁻¹ := by
    simpa only [Nat.cast_ofNat] using ratio_le (a := 6) (b := blsOrder) (by decide) (by decide)
  refine (add_le_add (add_le_add prep le_rfl) le_rfl).trans ?_
  unfold budget
  have six := ENNReal.mul_ne_top (show (6 : ℝ≥0∞) ≠ ∞ by finiteness) (unit_ne_top 128)
  have rest := ENNReal.mul_ne_top (show (24 : ℝ≥0∞) ≠ ∞ by finiteness) (unit_ne_top 128)
  have first := ENNReal.add_ne_top.mpr ⟨unit_ne_top 128, six⟩
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨first, rest⟩) (unit_ne_top _)).mp
  rw [ENNReal.toReal_add first rest, ENNReal.toReal_add (unit_ne_top _) six]
  norm_num [ENNReal.toReal_pow]

theorem total_lt_one :
    (6 : ℝ≥0∞) / blsOrder + 6 * (2 ^ 128 : ℝ≥0∞)⁻¹ + budget < 1 :=
  total_le.trans_lt (ENNReal.inv_lt_one.mpr (one_lt_pow₀ (by norm_num) (by decide)))

end DeviceBinding.AcceptedTranscript.G1.FourWalletRetry
