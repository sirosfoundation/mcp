-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ChallengeRates
import DeviceBinding.MixedChallenge

/-! # Joint loss for a core, range, pseudonym and device tuple

The first three slots read the scalar residue of a 48-byte word. The fourth
reads the device tuple. The branches of the maximum include the padding in
the shared answer space. Multiplying its fraction by the charged query count
gives the loss term *inside* the ideal four-slot first-accepting experiment.
The oracle translations, signature assumptions and optional batch verification
have separate terms. -/

namespace DeviceBinding

noncomputable def fourSlot (p : Profile) (limbs reps bits : Nat) (i : Fin 4) :
    Socket.PairSlot (MixedChallenge p limbs reps bits) :=
  if i = 3 then mixedDeviceSlot p limbs reps bits else mixedScalarSlot p limbs reps bits

noncomputable def fourEll (p : Profile) (limbs reps bits : Nat) : Nat :=
  max (mixedScalarSlot p limbs reps bits).ell (mixedDeviceSlot p limbs reps bits).ell

theorem fourSlotBounds (p : Profile) (limbs reps bits : Nat) (i : Fin 4) :
    (fourSlot p limbs reps bits i).Bound ∧
      (fourSlot p limbs reps bits i).ell ≤ fourEll p limbs reps bits := by
  unfold fourSlot fourEll
  split
  · exact ⟨mixedDeviceSlot_bound p limbs reps bits, Nat.le_max_right ..⟩
  · exact ⟨mixedScalarSlot_bound p limbs reps bits, Nat.le_max_left ..⟩

/-- Cross-multiplied fraction for all four slots together. -/
def FourSlotRate (p : Profile) (limbs reps bits a : Nat) : Prop :=
  fourEll p limbs reps bits * 2 ^ 218 <
    (a * 2 ^ 90 + 1) * Fintype.card (MixedChallenge p limbs reps bits)

set_option exponentiation.threshold 384 in
private theorem fourSlotRate_of_device {p : Profile} {limbs reps bits a : Nat}
    (h : DeviceRateBound p limbs reps bits a) :
    FourSlotRate p limbs reps bits a := by
  let D := Fintype.card (DeviceAnswer p limbs reps bits)
  let W := Fintype.card FieldWord
  let s := wordModulusFibreCeiling bbsScalarOrder
  let d := (deviceDerivedSlot p limbs reps bits).ell
  let c := a * 2 ^ 90 + 1
  have hs : s * 2 ^ 218 < W := by
    dsimp only [s, W]
    rw [Fintype.card_fin]
    decide
  have hs' : s * 2 ^ 218 < c * W :=
    hs.trans_le (Nat.le_mul_of_pos_left W (Nat.succ_pos _))
  have hd : d * 2 ^ 218 < c * D := h
  have hD : 0 < D := Fintype.card_pos
  have hW : 0 < W := Fintype.card_pos
  unfold FourSlotRate fourEll
  rw [Fintype.card_prod]
  change max (s * D) (d * W) * 2 ^ 218 < c * (W * D)
  rcases Nat.le_total (s * D) (d * W) with hle | hle
  · rw [max_eq_right hle]
    calc d * W * 2 ^ 218 = (d * 2 ^ 218) * W := Nat.mul_right_comm _ _ _
         _ < (c * D) * W := Nat.mul_lt_mul_of_pos_right hd hW
         _ = c * (W * D) := by rw [Nat.mul_assoc, Nat.mul_comm D W]
  · rw [max_eq_left hle]
    calc s * D * 2 ^ 218 = (s * 2 ^ 218) * D := Nat.mul_right_comm _ _ _
         _ < (c * W) * D := Nat.mul_lt_mul_of_pos_right hs' hD
         _ = c * (W * D) := Nat.mul_assoc _ _ _

/-- The recommended configurations give the same three rate ceilings after
including all three differently tagged scalar slots in the common experiment. -/
theorem recommendedFourSlotRates (p : Profile) :
    FourSlotRate p 8 1 128 9 ∧ FourSlotRate p 6 1 128 7 ∧ FourSlotRate p 4 2 112 1 := by
  obtain ⟨h64, h96, h128⟩ := recommendedDeviceRates p
  exact ⟨fourSlotRate_of_device h64, fourSlotRate_of_device h96, fourSlotRate_of_device h128⟩

end DeviceBinding
