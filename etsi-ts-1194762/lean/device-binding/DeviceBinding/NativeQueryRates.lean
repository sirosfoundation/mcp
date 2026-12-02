-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedRates

/-! # Four-slot extraction loss at a native query budget

These are bounds on the ideal extractor's loss term alone. The eight
additional positions are the four decoration lookups and four verifier
lookups in the native game. -/

namespace DeviceBinding

set_option exponentiation.threshold 384

/-- Cross-multiplied form of the native loss being strictly below 2⁻ᵇ. -/
def NativeLossBelow (p : Profile) (limbs reps bits q b : Nat) : Prop :=
  ((q + 8) * 2 ^ b) * fourEll p limbs reps bits <
    Fintype.card (MixedChallenge p limbs reps bits)

private theorem lossBelow_of_rate {p : Profile} {limbs reps bits a q b : Nat}
    (h : FourSlotRate p limbs reps bits a)
    (budget : ((q + 8) * 2 ^ b) * (a * 2 ^ 90 + 1) ≤ 2 ^ 218) :
    NativeLossBelow p limbs reps bits q b := by
  let C := (q + 8) * 2 ^ b
  let N := Fintype.card (MixedChallenge p limbs reps bits)
  let e := fourEll p limbs reps bits
  have hC : 0 < C := by dsimp [C]; positivity
  have h' : (C * e) * 2 ^ 218 < N * 2 ^ 218 := calc
    (C * e) * 2 ^ 218 = C * (e * 2 ^ 218) := Nat.mul_assoc ..
    _ < C * ((a * 2 ^ 90 + 1) * N) := Nat.mul_lt_mul_of_pos_left h hC
    _ = (C * (a * 2 ^ 90 + 1)) * N := (Nat.mul_assoc ..).symm
    _ ≤ 2 ^ 218 * N := Nat.mul_le_mul_right N budget
    _ = N * 2 ^ 218 := Nat.mul_comm ..
  exact Nat.lt_of_mul_lt_mul_right h'

/-- For either challenge profile and at most 2⁶⁴ native challenge queries,
    the recommended 64-, 96-, and 128-bit limb configurations have ideal
    extraction losses strictly below 2⁻⁶⁰, 2⁻⁶¹ and 2⁻⁶³, respectively. -/
theorem nativeLossAtMost64 (p : Profile) (q : Nat) (hq : q ≤ 2 ^ 64) :
    NativeLossBelow p 8 1 128 q 60 ∧
    NativeLossBelow p 6 1 128 q 61 ∧
    NativeLossBelow p 4 2 112 q 63 := by
  obtain ⟨h64, h96, h128⟩ := recommendedFourSlotRates p
  refine ⟨lossBelow_of_rate h64 ?_, lossBelow_of_rate h96 ?_, lossBelow_of_rate h128 ?_⟩
  all_goals
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hq 8)))
    decide

end DeviceBinding
