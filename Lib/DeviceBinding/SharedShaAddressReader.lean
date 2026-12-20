-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaAdaptive

/-! # Recognizing a registered XMD expansion at its first public SHA input

A public client may request the bytes of the initial SHA call directly. The
reader therefore works on physical byte addresses and checks the full frame.
-/
namespace DeviceBinding.SharedShaXmd

private def registeredSlot (tagLength : Option UInt8) : Option (Fin 3) :=
  (List.finRange 3).find? fun slot => some (UInt8.ofNat (mixedScalarDST slot).size) == tagLength

private theorem registeredSlot_tag (slot : Fin 3) :
    registeredSlot (some (UInt8.ofNat (mixedScalarDST slot).size)) = some slot := by
  fin_cases slot <;> decide

private theorem b0_lastByte (msg dst : ByteArray) :
    (b0Key msg dst).data.toList.getLast? = some (UInt8.ofNat dst.size) := by
  simp only [b0Key, dstPrime, ByteArray.data_append, ByteArray.push, Array.toList_append,
    Array.toList_push, ← List.append_assoc, List.getLast?_concat]

private def payloadAt (key dst : ByteArray) : ByteArray :=
  ⟨((key.data.toList.drop 64).take (key.size - (68 + dst.size))).toArray⟩

private theorem payloadAt_b0 (msg dst : ByteArray) : payloadAt (b0Key msg dst) dst = msg := by
  unfold payloadAt
  rw [b0Key_size]
  have width : 68 + msg.size + dst.size - (68 + dst.size) = msg.size := by omega
  rw [width]
  simp only [b0Key, ByteArray.data_append, Array.toList_append, Array.toList_replicate,
    List.append_assoc]
  rw [List.drop_left' (by simp)]
  rw [List.take_left' (by rfl)]

/-- Test a candidate DST against every byte of the XMD first input. -/
def readB0Payload (key dst : ByteArray) : Option ByteArray :=
  let msg := payloadAt key dst
  if key = b0Key msg dst then some msg else none

theorem readB0Payload_spec (key dst msg : ByteArray) :
    readB0Payload key dst = some msg ↔ key = b0Key msg dst := by
  constructor
  · intro h
    simp only [readB0Payload] at h
    split at h
    next he => simpa only [Option.some.inj h] using he
    next => contradiction
  · rintro rfl
    simp [readB0Payload, payloadAt_b0]

/-- The selected slot and message of a canonical first-block address. On all
other addresses the checked reconstruction returns `none`. -/
def readRegisteredB0 (key : ByteArray) : Option (Fin 3 × ByteArray) := do
  let slot ← registeredSlot key.data.toList.getLast?
  let dst := mixedScalarDST slot
  let msg := payloadAt key dst
  if key = b0Key msg dst then some (slot, msg) else none

@[simp] theorem readRegisteredB0_b0 (slot : Fin 3) (msg : ByteArray) :
    readRegisteredB0 (b0Key msg (mixedScalarDST slot)) = some (slot, msg) := by
  unfold readRegisteredB0
  rw [b0_lastByte, registeredSlot_tag]
  simp [payloadAt_b0]

/-- Decoding succeeds exactly at the physical key of the returned slot and
message. This includes raw accesses before any explicit high-level XMD call. -/
theorem readRegisteredB0_spec (key : ByteArray) (slot : Fin 3) (msg : ByteArray) :
    readRegisteredB0 key = some (slot, msg) ↔ key = b0Key msg (mixedScalarDST slot) := by
  constructor
  · intro h
    unfold readRegisteredB0 at h
    obtain ⟨i, _, hs⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at hs
    split at hs
    next he =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      exact he
    next => contradiction
  · rintro rfl
    exact readRegisteredB0_b0 slot msg

end DeviceBinding.SharedShaXmd
