-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayNative
import DeviceBinding.SharedShaTargetOracle

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd

private theorem registeredBlockSize {dst : ByteArray} (h : dst ∈ publicXmdTags) :
    34 + dst.size ≤ 108 ∧ 34 + dst.size ≠ 102 := by
  rcases List.mem_append.mp h with h | h <;>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h <;> fin_cases i <;> decide

/-- Neither seeded XMD round at a registered scalar or device-field DST has
the length of a binding preimage. This holds for any candidate seed. -/
theorem binding_not_xmd_block (digest : BindingDigest) (tail : DeviceBindingTailBytes)
    (seed : Nat) (round : UInt8) (dst : ByteArray) (known : dst ∈ publicXmdTags) :
    bindingAddress digest tail ≠ blockKey seed round dst := by
  intro he
  have hl := bindingAddress_size_lower digest tail
  rw [he, blockKey_size] at hl
  have hmax := (registeredBlockSize known).1
  omega

/-- The 102-octet transfer preimage also misses both seeded block addresses
at every registered DST, irrespective of the seed or round. -/
theorem transfer_not_xmd_block {limbs reps : Nat} (digest : BindingDigest) (j : Fin limbs) (t : Fin reps)
    (seed : Nat) (round : UInt8) (dst : ByteArray) (known : dst ∈ publicXmdTags) :
    transferAddress digest j t ≠ blockKey seed round dst := by
  intro he
  have hsize := congrArg ByteArray.size he
  rw [transferAddress_size, blockKey_size] at hsize
  exact (registeredBlockSize known).2 hsize.symm

/-- A binding digest is a direct SHA lookup, including in the external-XMD
simulation. Its public byte address is outside the XMD b0 classifier. -/
theorem binding_not_xmd (digest : BindingDigest) (tail : DeviceBindingTailBytes) :
    readAuthenticationB0 (bindingAddress digest tail) = none := by
  cases he : readAuthenticationB0 (bindingAddress digest tail) with
  | none => rfl
  | some site => exact (bindingAddress_ne_b0 digest tail site.2 site.1
      ((readAuthenticationB0_spec _ _ _).mp he).2).elim

theorem transfer_not_xmd {limbs reps : Nat} (digest : BindingDigest) (j : Fin limbs) (t : Fin reps) :
    readAuthenticationB0 (transferAddress digest j t) = none := by
  cases he : readAuthenticationB0 (transferAddress digest j t) with
  | none => rfl
  | some site => exact (transferAddress_ne_b0 digest j t site.2 site.1
      ((readAuthenticationB0_spec _ _ _).mp he).2).elim

/-- On a held raw transfer word the external-XMD simulation can continue
immediately with that exact word and the unchanged snapshot. -/
theorem target_transfer_cached {A : Type} {limbs reps : Nat} (digest word : BindingDigest)
    (j : Fin limbs) (t : Fin reps) (next : BindingDigest → OracleComp Raw A) (table : Cache)
    (held : table (transferAddress digest j t) = some word) :
    targetClient readAuthenticationB0 (raw (transferAddress digest j t) >>= next) table =
      targetClient readAuthenticationB0 (next word) table :=
  targetClient_direct_cached readAuthenticationB0 _ next table word (transfer_not_xmd digest j t) held

/-- The cached root callback uses the exact previous inner and outer words.
The condition on the message address is needed for arbitrary byte-valued
logical keys; the binding-address condition follows from its framing. -/
theorem target_root_cached {A : Type} (key : LogicalDeviceKey) (inner root : BindingDigest)
    (next : BindingDigest → OracleComp Raw A) (table : Cache)
    (hMessage : readAuthenticationB0 key.1 = none) (hInner : table key.1 = some inner)
    (hOuter : table (bindingAddress inner key.2) = some root) :
    targetClient readAuthenticationB0 (do
      let word ← raw key.1
      let bound ← raw (bindingAddress word key.2)
      next bound) table = targetClient readAuthenticationB0 (next root) table := by
  rw [targetClient_direct_cached readAuthenticationB0 _ _ table inner hMessage hInner]
  exact targetClient_direct_cached readAuthenticationB0 _ next table root (binding_not_xmd inner key.2) hOuter

end DeviceBinding.SharedShaReplay
