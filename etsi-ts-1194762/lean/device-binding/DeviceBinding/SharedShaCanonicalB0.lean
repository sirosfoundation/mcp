-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaAddressReader
import DeviceBinding.SharedShaReplayAddresses

/-! # Recognition of every normalized first SHA-256 input for 48-octet XMD

The terminal octet determines the DST length. A complete byte-for-byte
reconstruction then tests the XMD frame, even when two tags have equal length.
-/
namespace DeviceBinding.SharedShaXmd

private def trailingDST (key : ByteArray) (width : Nat) : ByteArray :=
  ⟨((key.data.toList.drop (key.size - (width + 1))).take width).toArray⟩

private theorem trailingDST_b0 (msg dst : ByteArray) :
    trailingDST (b0Key msg dst) dst.size = dst := by
  unfold trailingDST
  rw [b0Key_size]
  have h : 68 + msg.size + dst.size - (dst.size + 1) = 67 + msg.size := by omega
  rw [h]
  let initialBytes := (⟨Array.replicate 64 0⟩ : ByteArray) ++ msg ++ ⟨#[0, 48, 0]⟩
  have plen : initialBytes.data.toList.length = 67 + msg.size := by
    change initialBytes.size = _
    simp only [initialBytes, ByteArray.size_append]
    change 64 + msg.size + 3 = _
    omega
  change ⟨(((initialBytes ++ dstPrime dst).data.toList.drop (67 + msg.size)).take dst.size).toArray⟩ = dst
  simp only [dstPrime, ByteArray.data_append, ByteArray.push, Array.toList_append, Array.toList_push]
  rw [List.drop_left' plen, List.take_left' (by rfl)]

/-- All canonical initial addresses classify, including public raw accesses
that precede any call to a scalar or field interface. -/
def readNormalizedB0 (key : ByteArray) : Option (ByteArray × ByteArray) := do
  let size ← key.data.toList.getLast?
  let dst := trailingDST key size.toNat
  let msg ← readB0Payload key dst
  pure (dst, msg)

private theorem canonical_last (msg dst : ByteArray) :
    (b0Key msg dst).data.toList.getLast? = some (UInt8.ofNat dst.size) := by
  simp only [b0Key, dstPrime, ByteArray.data_append, ByteArray.push, Array.toList_append,
    Array.toList_push, ← List.append_assoc, List.getLast?_concat]

@[simp] theorem readNormalizedB0_b0 (msg dst : ByteArray) (norm : dst.size < 256) :
    readNormalizedB0 (b0Key msg dst) = some (dst, msg) := by
  unfold readNormalizedB0
  rw [canonical_last]
  change (readB0Payload (b0Key msg dst) (trailingDST (b0Key msg dst) (UInt8.ofNat dst.size).toNat) >>= fun text => some (trailingDST (b0Key msg dst) (UInt8.ofNat dst.size).toNat, text)) = _
  simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt norm, trailingDST_b0]
  rw [(readB0Payload_spec _ _ _).mpr rfl]
  rfl

theorem readNormalizedB0_sound (key dst msg : ByteArray)
    (h : readNormalizedB0 key = some (dst, msg)) : key = b0Key msg dst := by
  unfold readNormalizedB0 at h
  obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨text, htext, hpair⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpair)
  exact (readB0Payload_spec _ _ _).mp htext

/-- Restrict the full frame reader to exactly the salt tags of the registered
scalar and device-field roles. -/
def publicXmdTags : List ByteArray :=
  (List.finRange 3).map mixedScalarDST ++ (List.finRange 3).map SharedShaReplay.deviceFieldDST

def readAuthenticationB0 (key : ByteArray) : Option (ByteArray × ByteArray) :=
  (readNormalizedB0 key).filter fun pair => decide (pair.1 ∈ publicXmdTags)

private theorem publicXmdTags_normalized (dst : ByteArray) (h : dst ∈ publicXmdTags) : dst.size < 256 := by
  rcases List.mem_append.mp h with h | h <;> obtain ⟨i, _, rfl⟩ := List.mem_map.mp h <;> fin_cases i <;> decide

theorem readAuthenticationB0_spec (key dst msg : ByteArray) :
    readAuthenticationB0 key = some (dst, msg) ↔ dst ∈ publicXmdTags ∧ key = b0Key msg dst := by
  simp only [readAuthenticationB0, Option.filter_eq_some_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨he, h⟩
    exact ⟨h, readNormalizedB0_sound _ _ _ he⟩
  · rintro ⟨h, rfl⟩
    exact ⟨readNormalizedB0_b0 _ _ (publicXmdTags_normalized _ h), h⟩

end DeviceBinding.SharedShaXmd
