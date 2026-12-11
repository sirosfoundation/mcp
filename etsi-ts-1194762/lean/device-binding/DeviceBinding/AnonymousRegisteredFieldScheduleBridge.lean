-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredKeyedPhysicalRows
import DeviceBinding.AnonymousSearchReplayRows

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {L limbs N honest : Nat}
variable (base : BbsEphRequest limbs N L)
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps

/-- A scheduled field collision in the physical family occurs at a tagged
row of the actual newest-first list and is therefore a T2 row event. -/
theorem scheduledFieldCollision_rows (p : Profile) (S T U V : Nat)
    (table : ByteArray → BindingDigest) (report : PhaseIndex limbs S T U V → Row)
    (c : Center) (a : Obs)
    (original : rowCenter base (report (.inl ())) = some c)
    (collision : scheduledFieldCollision base p table c a report) :
    rowsFieldCollision base p table c a
      (evalCollect report (selectOriginal (rowCenter base) p S T U V)
        (passCount p limbs S T U V) 0 []) S T U V := by
  obtain ⟨r,i,b,parsed,hit⟩ := collision
  let job : PhaseIndex limbs S T U V := .inr (.inr (.inr (.inl (c.binding,r.map (scheduledRound p),i))))
  have size : (choices (limbs := limbs) p S T U V c).length+1 = passCount p limbs S T U V := by
    rw [choices_length]
    unfold passCount
    cases p <;> simp <;> omega
  have rows := taggedRows_exact report (rowCenter base) p c original
  simp only [size] at rows
  have mem : (job,report job) ∈ taggedRows p c
      (evalCollect report (selectOriginal (rowCenter base) p S T U V)
        (passCount p limbs S T U V) 0 []) := by
    rw [rows]
    apply List.mem_map.mpr
    exact ⟨job,mem_fieldChoice p c r i,rfl⟩
  exact ⟨r,i,report job,b,mem,parsed,hit⟩

end DeviceBinding.AnonymousEnrollment.Search
