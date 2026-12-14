-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FourWalletRetryBudget
import HonestFourBbsPhysical


namespace DeviceBinding.AcceptedTranscript.G2

open G9 CanonicalFourSlot Socket OracleComp OracleSpec G1 SharedShaReplay SharedShaXmd
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000


open G1.FourWalletRetry ENNReal
theorem physical_six_budget {L k : Nat} {cfg : TransferConfig}
    (h : FourEntryHolderConfig L 6 6 k TomPoint cfg)
    (tc : cfg = ⟨128,2,112,8⟩) (count : h.deviceContext.stmt.commitments.length = 4)
    (sets : h.deviceContext.sets = 32) :
    bbsFirstAttemptLoss 6 6 + bbsAttemptSamplerLoss 6 6 + 1 / 2^256 +
      remainingLoss h signerTail ≤ 24 * (2^128 : ℝ≥0∞)⁻¹ + 1 / 2^256 := by
  subst cfg
  unfold remainingLoss
  rw [count,sets]
  refine le_trans (le_of_eq ?_) (add_le_add abort_and_sampler_le (le_refl ((1 : ℝ≥0∞) / 2^256)))
  ac_rfl

end DeviceBinding.AcceptedTranscript.G2
