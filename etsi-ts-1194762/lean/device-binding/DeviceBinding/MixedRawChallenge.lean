-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedChallenge

/-! # Retaining raw device derivations in the common answer

An ideal interface can expose a raw derivation table alongside its binding
root. This raw common answer retains that table for the oracle simulation.
A compact proof uses the earlier typed answer and carries the unused device
bits as padding. The equivalence below supplies the projection, reconstructs
the raw answer when necessary and scales incompatibility counts for the larger
finite space. It applies to a fixed transfer configuration and profile.
-/

open OracleComp OracleSpec

namespace DeviceBinding

set_option exponentiation.threshold 1024

abbrev RawDeviceAnswer (limbs reps : Nat) := BindingDigest × RawDeviceDerivations limbs reps

abbrev RawMixedChallenge (limbs reps : Nat) := FieldWord × RawDeviceAnswer limbs reps

/-- The extra raw experiment coordinates are exactly the device padding. -/
def rawMixedAnswerEquiv (p : Profile) (limbs reps bits : Nat) (h : bits ≤ 384) :
    RawMixedChallenge limbs reps ≃
      MixedChallenge p limbs reps bits × DiscardedDeviceBits p limbs reps bits :=
  let e := (Equiv.prodCongr (Equiv.refl BindingDigest)
    (deviceDerivationEquiv p limbs reps bits h)).trans
      (Equiv.prodAssoc BindingDigest (ChallengeWords p limbs reps bits)
        (DiscardedDeviceBits p limbs reps bits)).symm
  (Equiv.prodCongr (Equiv.refl FieldWord) e).trans
    (Equiv.prodAssoc FieldWord (DeviceAnswer p limbs reps bits)
      (DiscardedDeviceBits p limbs reps bits)).symm

theorem rawMixedAnswerEquiv_fst (p : Profile) (limbs reps bits : Nat) (h : bits ≤ 384)
    (a : RawMixedChallenge limbs reps) :
    (rawMixedAnswerEquiv p limbs reps bits h a).1 =
      (a.1, projectDeviceTuple p limbs reps bits h a.2) := rfl

/-- Independent uniform raw tables keep the exact typed mixed answer distribution. -/
theorem rawMixedAnswer_uniform (p : Profile) (limbs reps bits : Nat) (h : bits ≤ 384) :
    (fun a => (rawMixedAnswerEquiv p limbs reps bits h a).1) <$>
        ($ᵗ (RawMixedChallenge limbs reps)) =ᵈ ($ᵗ (MixedChallenge p limbs reps bits)) := by
  let e := rawMixedAnswerEquiv p limbs reps bits h
  let : Nonempty (DiscardedDeviceBits p limbs reps bits) := ⟨(e (0, 0, fun _ => 0)).2⟩
  let : SampleableType (DiscardedDeviceBits p limbs reps bits) := SampleableType.ofFintype _
  exact uniform_projection_of_equiv e

/-- Keep the typed slot's compatibility predicate while retaining every raw oracle word. -/
def rawMixedSlot (p : Profile) (limbs reps bits : Nat) (h : bits ≤ 384)
    (slot : Socket.PairSlot (MixedChallenge p limbs reps bits)) :
    Socket.PairSlot (RawMixedChallenge limbs reps) :=
  paddedPairSlot (rawMixedAnswerEquiv p limbs reps bits h) slot

theorem rawMixedSlot_bound (p : Profile) (limbs reps bits : Nat) (h : bits ≤ 384)
    (slot : Socket.PairSlot (MixedChallenge p limbs reps bits)) (hslot : slot.Bound) :
    (rawMixedSlot p limbs reps bits h slot).Bound := paddedPairSlot_bound _ _ hslot

end DeviceBinding
