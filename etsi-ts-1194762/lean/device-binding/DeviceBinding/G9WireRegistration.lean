-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9WirePriced

/-! Binding the wire budget to registered device dimensions. -/

namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire
open SharedShaReplay SharedShaReplay.AuxiliaryCommon
variable {limbs coreCount L : ℕ} (base : BbsEphRequest limbs coreCount L)

include base in
theorem limb_count : limbs ≤ 8 := by
  let attr := base.layout.deviceAttribute
  rw [attr.limbCount]
  rcases attr.bitsAllowed with h | h | h <;> rw [h] <;> decide

theorem transfer_rows (valid : base.transfer.Valid) : limbs * base.transfer.reps ≤ 32 :=
  Nat.mul_le_mul (limb_count base) valid.repsMax

theorem transfer_conditions (valid : base.transfer.Valid) :
    base.transfer.bc ≤ 256 ∧ limbs * base.transfer.reps ≤ 65536 ∧
      128 ≤ base.transfer.bc * base.transfer.reps := by
  refine ⟨le_trans valid.challengeMax (by decide),le_trans (transfer_rows base valid) (by decide),?_⟩
  rw [Nat.mul_comm]
  exact valid.challengeBitsTotal

theorem verifier_allowance (valid : base.transfer.Valid) (profile : Profile) :
    limbs * base.transfer.reps + 19 + nativePaQueries profile ≤
      if profile = .separatePA then 435 else 51 := by
  have n := transfer_rows base valid
  cases profile <;> simp [nativePaQueries] <;> omega

end DeviceBinding.AcceptedTranscript.G9.PhysicalWire
