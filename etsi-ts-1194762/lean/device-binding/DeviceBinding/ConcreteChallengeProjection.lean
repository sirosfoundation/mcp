-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ChallengeProjection

/-! # The padded representation of primitive device replies

The ACL2 byte projection supplies the big-endian SHA-256 and XMD words and the
little-endian SHAKE round word. This module starts at those finite integers.
It pads the narrow words and proves that the typed verifier still sees
exactly their native prefixes, bits and field words. The padding here is
zero and the statement is deterministic.
-/

namespace DeviceBinding

set_option exponentiation.threshold 1024

/-- Raw replies at their Annex widths, with PA words only for separate PA. -/
structure PrimitiveDeviceReplies (profile : Profile) (limbs reps : Nat) where
  transfer : Fin limbs → Fin reps → BindingDigest
  onCurve : FieldWord
  link : FieldWord
  sm : Fin (2 ^ 128)
  pa : PAWords profile

private def padHigh (width : Nat) (h : width ≤ 384) (raw : Fin (2 ^ width)) : FieldWord :=
  (splitRawWord width h).symm (raw, 0)

private theorem padHigh_prefix (width : Nat) (h : width ≤ 384) (raw : Fin (2 ^ width)) :
    (padHigh width h raw).val / 2 ^ (384 - width) = raw.val := by
  rw [← splitRawWord_prefix_val width h (padHigh width h raw)]
  exact congrArg (fun x => x.1.val) ((splitRawWord width h).apply_symm_apply (raw, 0))

private def paAt : (p : Profile) → PAWords p → SMRound → FieldWord
  | .sharedBit, _, _ => 0
  | .separatePA, entries, i => entries i

/-- Use the same raw coordinates as the finite oracle, with unused bits set to zero. -/
def PrimitiveDeviceReplies.padded {p : Profile} {limbs reps : Nat} (raw : PrimitiveDeviceReplies p limbs reps) :
    RawDeviceDerivations limbs reps
  | .inl (j, t) => padHigh 256 (by decide) (raw.transfer j t)
  | .inr (.inl ()) => raw.onCurve
  | .inr (.inr (.inl ())) => raw.link
  | .inr (.inr (.inr (.inl ()))) => padHigh 128 (by decide) raw.sm
  | .inr (.inr (.inr (.inr i))) => paAt p raw.pa i

/-- The projections read the native high SHA-256 bits and low-to-high SHAKE round
    bits, keeping all 384 bits of each XMD word. -/
theorem PrimitiveDeviceReplies.project_padded {p : Profile} {limbs reps : Nat}
    (raw : PrimitiveDeviceReplies p limbs reps) (bc : Nat) (h : bc ≤ 256) :
    let projected := (deviceDerivationEquiv p limbs reps bc (by omega) raw.padded).1
    (∀ j t, (projected.transfer j t).val = (raw.transfer j t).val / 2 ^ (256 - bc)) ∧
    projected.onCurve = raw.onCurve ∧
    projected.link = raw.link ∧
    (∀ i, projected.smBit i = decide (raw.sm.val / 2 ^ i.val % 2 = 1)) ∧
    projected.pa = raw.pa := by
  dsimp only
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · intro j t
    change ((splitRawWord bc (by omega) (padHigh 256 (by decide) (raw.transfer j t))).1).val = _
    have hp := padHigh_prefix 256 (by decide) (raw.transfer j t)
    change (padHigh 256 (by decide) (raw.transfer j t)).val / 2 ^ 128 = _ at hp
    rw [splitRawWord_transfer_prefix bc h, hp]
  · intro i
    rw [show (deviceDerivationEquiv p limbs reps bc (by omega) raw.padded).1.smBit i =
        _ from smSplit_bit (padHigh 128 (by decide) raw.sm) i]
    have hp := padHigh_prefix 128 (by decide) raw.sm
    change (padHigh 128 (by decide) raw.sm).val / 2 ^ 256 = _ at hp
    rw [hp]
  · cases p <;> rfl

end DeviceBinding
