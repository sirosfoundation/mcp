-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmCompleteness

/-! # Numerical honest failure budgets for the two typed six-message layouts

Includes two issuer refusal exponents and the ordinary PM mask charge.
The BBS, DATE and PM tapes here use ideal scalars. These are bounds on
honest failure, not concrete security levels. -/

namespace DeviceBinding.DatePm
open AcceptedTranscript AcceptedTranscript.G2 Star Socket ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem six (n : ℕ) (hn : n ≤ 3) :
    2 / (blsOrder : ℝ≥0∞) +
      (BbsDate.Config.Single.allowance 5 n + (blsOrder : ℝ≥0∞)⁻¹) ≤
      (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  unfold BbsDate.Config.Single.allowance bbsFirstAttemptLoss bbsRandomizerZeroLoss
    bbsChallengeZeroLoss bbsResponseZeroLoss
  have n3 : (n : ℝ≥0∞) ≤ 3 := by exact_mod_cast hn
  have n11 : ((3 + 5 + n : ℕ) : ℝ≥0∞) ≤ 11 := by exact_mod_cast (show 3 + 5 + n ≤ 11 by omega)
  refine (add_le_add le_rfl (add_le_add (add_le_add
    (ENNReal.div_le_div_right n3 _) (add_le_add le_rfl (add_le_add le_rfl
      (ENNReal.div_le_div_right n11 _)))) le_rfl)).trans ?_
  have hb : 0 < blsOrder := by decide
  have hw : 0 < fieldWordCount := by decide
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_add, blsOrder,
    wordModulusFibreCeiling, fieldWordCount, bbsScalarOrder]

end DeviceBinding.DatePm
