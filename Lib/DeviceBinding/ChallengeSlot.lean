-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ChallengeBound
import Socket.Slot.Derived

/-! # The finite device challenge tuple as a derived socket slot -/

namespace DeviceBinding

/-- The device slot retains the 256-bit binding digest and compares its derived words. -/
noncomputable def deviceDerivedSlot (p : Profile) (limbs reps bits : Nat) :
    Socket.DerivedSlot (BindingDigest × ChallengeWords p limbs reps bits) := by
  classical
  exact
    { Root := BindingDigest
      Sub := ChallengeWords p limbs reps bits
      root := Prod.fst
      sub := Prod.snd
      compat := fun c x => decide (Compatible c x)
      ell := Fintype.card BindingDigest * incompatibleChallengeCount p limbs reps bits }

/-- Compatibility of actual slot answers is exactly the parsed local fork condition. -/
theorem deviceDerivedSlot_compat_iff {p : Profile} {limbs reps bits : Nat}
    (c c' : BindingDigest × ChallengeWords p limbs reps bits) :
    (deviceDerivedSlot p limbs reps bits).toPair.compat c c' = true ↔ Compatible c.2 c'.2 := by
  classical
  change decide (Compatible c.2 c'.2) = true ↔ Compatible c.2 c'.2
  exact decide_eq_true_iff

/-- Uniform slot 2 compatibility bound for each typed centre and either registered profile. -/
theorem deviceDerivedSlot_bound (p : Profile) (limbs reps bits : Nat) :
    (deviceDerivedSlot p limbs reps bits).toPair.Bound := by
  classical
  intro c
  constructor
  · change decide (Compatible c.2 c.2) = false
    exact decide_eq_false (compatible_irrefl c.2)
  · change (Finset.univ.filter fun x : BindingDigest × ChallengeWords p limbs reps bits =>
      decide (Compatible c.2 x.2) = false).card ≤
        Fintype.card BindingDigest * incompatibleChallengeCount p limbs reps bits
    simpa only [decide_eq_false_iff_not] using
      (incompatible_tuple_count_le (Root := BindingDigest) c.2)

end DeviceBinding
