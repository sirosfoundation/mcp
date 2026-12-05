-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaShakeProjection

/-! # Which challenges a physical SHAKE replay actually changes

The registered digest and the public SHA function are fixed. Both profiles
then keep the transfer and link challenges. In shared-bit mode precisely a
distinct 128-bit response produces an SM fork; separate-PA retains its PA
challenge in every round. These are statements about the specified primitive
derivations, independent of whether the replay ultimately verifies.
-/
namespace DeviceBinding.SharedShaReplay.ShakeFork
open SharedShaXmd ShakeProjection OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500

variable (shaFn : ByteArray → BindingDigest) (left right : ByteArray → Prefix128)
variable (limbs reps bits : Nat) (fits : bits ≤ 384) (key : LogicalDeviceKey)

theorem physical_transfer_link_fixed (profile : Profile) :
    (fixedDeviceAnswer shaFn left profile limbs reps bits fits key).2.transfer =
        (fixedDeviceAnswer shaFn right profile limbs reps bits fits key).2.transfer ∧
    fieldChallenge (fixedDeviceAnswer shaFn left profile limbs reps bits fits key).2.link =
        fieldChallenge (fixedDeviceAnswer shaFn right profile limbs reps bits fits key).2.link := by
  cases profile <;> exact ⟨rfl, rfl⟩

theorem physical_sharedBit_smFork_iff :
    SMFork (fixedDeviceAnswer shaFn left .sharedBit limbs reps bits fits key).2
      (fixedDeviceAnswer shaFn right .sharedBit limbs reps bits fits key).2 ↔
      left (address (fixedRoot shaFn key)) ≠ right (address (fixedRoot shaFn key)) := by
  rw [sharedBit_smFork_iff]
  have changeBits (f : ByteArray → Prefix128) :
      (fixedDeviceAnswer shaFn f .sharedBit limbs reps bits fits key).2.smBit = bitsEquiv (f (address (fixedRoot shaFn key))) :=
    projectVerifier_smBit shaFn f .sharedBit limbs reps bits fits _
  rw [changeBits left, changeBits right]
  exact not_congr bitsEquiv.injective.eq_iff

/-- At the original root a uniform replacement fails to change a shared-bit
round with probability exactly 2⁻¹²⁸. Acceptance of the replay and its
selection of this same root are separate conditions. -/
theorem physical_sharedBit_no_smFork_rate :
    let addr := address (fixedRoot shaFn key)
    let original := (fixedDeviceAnswer shaFn left .sharedBit limbs reps bits fits key).2
    Pr{let word ← $ᵗ Prefix128}[¬ SMFork original
      (fixedDeviceAnswer shaFn (Function.update left addr word) .sharedBit limbs reps bits fits key).2] =
        ((2 ^ 128 : Nat) : ℝ≥0∞)⁻¹ := by
  dsimp only
  let addr := address (fixedRoot shaFn key)
  rw [prEvent_congr _ _ (fun word => word = left addr) (fun word => ?_)]
  · simpa only [Prefix128, Fintype.card_fin] using SampleableType.prEvent_uniformSample_eq_singleton (left addr)
  · rw [physical_sharedBit_smFork_iff, Function.update_self, not_not]
    exact eq_comm

theorem physical_separatePA_no_smFork :
    ¬ SMFork (fixedDeviceAnswer shaFn left .separatePA limbs reps bits fits key).2
      (fixedDeviceAnswer shaFn right .separatePA limbs reps bits fits key).2 := by
  rintro ⟨i, _, differ⟩
  exact differ rfl

end DeviceBinding.SharedShaReplay.ShakeFork
