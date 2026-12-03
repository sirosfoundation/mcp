-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaDirectReader
import DeviceBinding.SharedShaReplayTarget

/-! # Routing direct SHA calls between typed device roles and the public port -/
namespace DeviceBinding.SharedShaReplay
open SharedShaXmd

abbrev DirectRole (limbs reps : Nat) := BindingKey limbs reps ⊕ TransferKey limbs reps

def directAddress {limbs reps : Nat} : DirectRole limbs reps → ByteArray
  | .inl (d, tail) => bindingAddress d (BindingTail.toBytes limbs reps tail)
  | .inr (d, j, t) => transferAddress d j t

/-- Dispatch on the physical length before decoding. A successful role
recognition re-encodes and compares the entire byte string. -/
def readDirect (limbs reps : Nat) (key : ByteArray) : Option (DirectRole limbs reps) :=
  if key.size = 102 then Sum.inr <$> readTransfer limbs reps key
  else if 113 ≤ key.size then Sum.inl <$> readBinding limbs reps key
  else none

theorem readDirect_address {limbs reps : Nat} (fits : limbs * reps ≤ 65536) (s : DirectRole limbs reps) :
    readDirect limbs reps (directAddress s) = some s := by
  cases s with
  | inl site =>
    obtain ⟨d,tail⟩ := site
    have size := bindingAddress_size_lower d (BindingTail.toBytes limbs reps tail)
    have bigger : (bindingAddress d (BindingTail.toBytes limbs reps tail)).size ≠ 102 := by omega
    simp only [directAddress, readDirect, bigger, ite_false, size, ite_true]
    rw [(readBinding_spec _ _ _).mpr rfl]
    rfl
  | inr site =>
    obtain ⟨d,j,t⟩ := site
    simp only [directAddress, readDirect, transferAddress_size, ite_true]
    rw [(readTransfer_spec fits _ _ _ _).mpr rfl]
    rfl

theorem readDirect_sound {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (key : ByteArray) (s : DirectRole limbs reps) (h : readDirect limbs reps key = some s) :
    key = directAddress s := by
  unfold readDirect at h
  split at h
  · obtain ⟨⟨d,j,t⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (readTransfer_spec fits _ _ _ _).mp hr
  · split at h
    · obtain ⟨⟨d,tail⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (readBinding_spec _ _ _).mp hr
    · cases h

theorem directAddress_injective {limbs reps : Nat} (fits : limbs * reps ≤ 65536) :
    Function.Injective (directAddress (limbs := limbs) (reps := reps)) := by
  intro a b h
  exact Option.some.inj (by rw [← readDirect_address fits a, h, readDirect_address fits b])

theorem directAddress_not_initial {limbs reps : Nat} (s : DirectRole limbs reps) :
    readAuthenticationB0 (directAddress s) = none := by
  cases s with
  | inl site => exact binding_not_xmd site.1 (BindingTail.toBytes limbs reps site.2)
  | inr site => exact transfer_not_xmd site.1 site.2.1 site.2.2

theorem directAddress_not_block {limbs reps : Nat} (s : DirectRole limbs reps) (seed : Nat)
    (round : UInt8) (tag : ByteArray) (registered : tag ∈ publicXmdTags) :
    directAddress s ≠ blockKey seed round tag := by
  cases s with
  | inl site => exact binding_not_xmd_block site.1 (BindingTail.toBytes limbs reps site.2) _ _ _ registered
  | inr site => exact transfer_not_xmd_block site.1 site.2.1 site.2.2 _ _ _ registered

end DeviceBinding.SharedShaReplay
