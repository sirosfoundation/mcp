-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CredentialDeviceWiring
import DeviceBinding.MixedRates

/-! # The mixed reply relation at the six-coordinate registration

Both challenge profiles admit a compatible reply for every original
answer in every slot. This statement concerns the challenge relation.
It does not promise a second accepting transcript. -/

namespace DeviceBinding.CredentialDevice
open Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

theorem compatible {A : Type} [Fintype A] (slot : PairSlot A) (bound : slot.Bound)
    (lt : slot.ell < Fintype.card A) (a : A) :
    ∃ b, b ≠ a ∧ slot.compat a b = true := by
  by_contra miss
  have every (b : A) : slot.compat a b = false := by
    by_cases eq : b = a
    · exact eq.symm ▸ (bound a).1
    exact Bool.eq_false_iff.mpr (fun ok => miss ⟨b,eq,ok⟩)
  have h := (bound a).2
  simp only [every,Finset.filter_true,Finset.card_univ] at h
  exact lt.not_ge h

theorem six_rate (p : Profile) :
    fourEll p 4 2 112 < Fintype.card (MixedChallenge p 4 2 112) := by
  have bound := (recommendedFourSlotRates p).2.2
  unfold FourSlotRate at bound
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ 218)
  rw [Nat.mul_comm (Fintype.card _)]
  exact bound.trans_le (Nat.mul_le_mul_right _ (by decide))

theorem all_slots (p : Profile) (i : Fin 4) (a : MixedChallenge p 4 2 112) :
    ∃ b, b ≠ a ∧ (fourSlot p 4 2 112 i).compat a b = true := by
  obtain ⟨valid,small⟩ := fourSlotBounds p 4 2 112 i
  exact compatible _ valid (small.trans_lt (six_rate p)) a

theorem native_slot (p : Profile) (a : MixedChallenge p 4 2 112) :
    ∃ b, b ≠ a ∧ (mixedDeviceSlot p 4 2 112).compat a b = true :=
  all_slots p 3 a

end DeviceBinding.CredentialDevice
