-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ChallengeSlot

/-! # Device slot loss for the three recommended transfer configurations

The inequalities are exact integer comparisons for ℓ/N, where ℓ is the
proved inclusive slot bound and N is the size of its entire tuple answer.
For the three rows of A.7.2.5 table 1, the bound is strictly below
`(a + 2⁻⁹⁰) · 2⁻¹²⁸` with `a = 9, 7, 1` respectively. The digest coordinate
cancels from this ratio. These bounds concern the fixed-configuration ideal
tuple oracle. Query multiplicity, the oracle-bridge loss and all other
components of a presentation have to be accounted for separately. -/

namespace DeviceBinding

/-- Cross-multiplied form of ℓ/N < (a + 2⁻⁹⁰) · 2⁻¹²⁸. -/
def DeviceRateBound (p : Profile) (limbs reps bits a : Nat) : Prop :=
  (deviceDerivedSlot p limbs reps bits).ell * 2 ^ 218 <
    ((a * 2 ^ 90) + 1) * Fintype.card (BindingDigest × ChallengeWords p limbs reps bits)

private theorem rate_of_words {p : Profile} {limbs reps bits a : Nat}
    (h : incompatibleChallengeCount p limbs reps bits * 2 ^ 218 <
      (a * 2 ^ 90 + 1) * (transferRowCount reps bits ^ limbs *
        fieldWordCount ^ 2 * smWordCount p)) : DeviceRateBound p limbs reps bits a := by
  unfold DeviceRateBound
  change (Fintype.card BindingDigest * incompatibleChallengeCount p limbs reps bits) * _ < _
  rw [Fintype.card_prod, card_challengeWords]
  calc _ = Fintype.card BindingDigest * (incompatibleChallengeCount p limbs reps bits * 2 ^ 218) :=
        Nat.mul_assoc _ _ _
    _ < _ := Nat.mul_lt_mul_of_pos_left h Fintype.card_pos
    _ = _ := Nat.mul_left_comm _ _ _

set_option exponentiation.threshold 384 in
/-- Eight 64-bit limbs, six 96-bit limbs, or four 128-bit limbs, for either profile. -/
theorem recommendedDeviceRates (p : Profile) :
    DeviceRateBound p 8 1 128 9 ∧ DeviceRateBound p 6 1 128 7 ∧ DeviceRateBound p 4 2 112 1 := by
  refine ⟨rate_of_words ?_, rate_of_words ?_, rate_of_words ?_⟩ <;> cases p <;> decide

end DeviceBinding
