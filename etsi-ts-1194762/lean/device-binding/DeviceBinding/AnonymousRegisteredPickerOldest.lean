-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchRegisteredPicker

/-! The registered selector retains the oldest physical original row. -/
namespace DeviceBinding.AnonymousEnrollment.Search
open Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
open OracleComp OracleSpec AcceptedTranscript Rewinding

variable {L limbs N honest S T U V : Nat}
variable (base : BbsEphRequest limbs N L) (p : Profile)
variable (fits : base.transfer.bc ≤ 256)
variable (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
local notation "Row" => LayoutRow base × WalletLog honest

/-- The selected original is the actual last row of the newest-first
registered physical schedule. -/
theorem pickRegistered_oldest (rows : List Row)
    (z : PickedRows Row p limbs S T U V)
    (picked : pickRegistered base p fits check S T U V rows = some z) :
    rows.getLast? = some z.original := by
  unfold pickRegistered at picked
  cases h : rows.getLast? with
  | none => simp [h] at picked
  | some original =>
    cases hc : rowCenter base original with
    | none => simp [h,hc] at picked
    | some c =>
      cases ha : original.1.parsed with
      | none => simp [h,hc,ha] at picked
      | some a =>
        simp [h,hc,ha] at picked
        cases picked
        rfl

end DeviceBinding.AnonymousEnrollment.Search
