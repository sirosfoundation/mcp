-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RegisteredSchemaXmd
import DeviceBinding.AuxiliaryBbsSeeds
import DeviceBinding.AuxiliaryPublicRouter

namespace DeviceBinding.SharedShaReplay

open AcceptedTranscript SharedShaXmd

/-- The registered A.7.1.4 schema digest's original SHA transcript, with
its canonical schema encoding as the final field. -/
def registeredSchemaAddress (schema : Octets) : ByteArray :=
  frame "ETSI-TS-119-476-2/BBS-CD/1/schema".toUTF8 [("schema", bytes schema)]

private theorem append_head (left right : ByteArray) (head : UInt8) (known : (octets left).head? = some head) :
    (octets (left ++ right)).head? = some head := by
  have nonempty : octets left ≠ [] := by intro nil; simp [nil] at known
  simp only [octets, ByteArray.data_append, Array.toList_append] at known nonempty ⊢
  rw [List.head?_append_of_ne_nil _ nonempty]
  exact known

private theorem frame_head (tag : ByteArray) (fields : List (String × ByteArray)) (head : UInt8)
    (initial : (octets (be 1 tag.size)).head? = some head) : (octets (frame tag fields)).head? = some head := by
  unfold frame
  generalize he : be 1 tag.size ++ tag = acc
  have starts := he ▸ append_head _ _ _ initial
  clear he initial
  induction fields generalizing acc with
  | nil => exact starts
  | cons field rest ih =>
    apply ih
    unfold appendField
    repeat apply append_head
    exact starts

/-- The original one-byte DST length starts the schema SHA transcript. -/
theorem registeredSchemaAddress_head (schema : Octets) :
    (octets (registeredSchemaAddress schema)).head? = some 33 := frame_head _ _ _ (by decide)

/-- The schema transcript retains the final byte of a valid schema. -/
theorem registeredSchemaAddress_tail (schema : Octets) (last : schema.getLast? = some 0) :
    (octets (registeredSchemaAddress schema)).getLast? = some 0 := by
  have nonempty : schema ≠ [] := by intro nil; simp [nil] at last
  simp only [registeredSchemaAddress, frame, List.foldl_cons, List.foldl_nil, appendField,
    octets, ByteArray.data_append, Array.toList_append, bytes]
  rw [List.getLast?_append_of_ne_nil _ nonempty]
  exact last

/-- Every public first-block XMD port with a nonempty one-byte DST misses
this schema cell. The schema digest stays in the ordinary SHA table. -/
theorem registeredSchema_readFirst_none (schema : Octets) (last : schema.getLast? = some 0)
    (dst : ByteArray) (tag : 0 < dst.size ∧ dst.size < 256) :
    AuxiliaryXmd.readFirst dst (registeredSchemaAddress schema) = none := by
  cases hit : AuxiliaryXmd.readFirst dst (registeredSchemaAddress schema) with
  | none => rfl
  | some digest =>
    have block := (registeredSchema_ne_xmd_keys (registeredSchemaAddress schema) (bytes []) dst
      (registeredSchemaAddress_tail schema last) tag).2
    exact (block digest.val 1 ((AuxiliaryXmd.readFirst_spec dst _ digest).mp hit).symm).elim

/-- The original registered schema SHA address is outside both nested
replay routers, with no change to the original raw lookup. -/
theorem registeredSchema_router_misses {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (schema : Octets) (last : schema.getLast? = some 0) :
    AuxiliaryCommon.readRole limbs reps (registeredSchemaAddress schema) = none ∧
      AuxiliaryXmd.readFirst AuxiliaryCommon.bbsTag (registeredSchemaAddress schema) = none := by
  refine ⟨?_, registeredSchema_readFirst_none schema last _ (by decide)⟩
  cases hit : AuxiliaryCommon.readRole limbs reps (registeredSchemaAddress schema) with
  | none => rfl
  | some role =>
    have same := AuxiliaryCommon.role_sound fits _ role hit
    rcases role with ⟨root,j,i⟩ | (seed | seed)
    · have hTransfer : (octets (transferAddress root j i)).head? = some 55 := frame_head _ _ _ (by decide)
      have hSchema := registeredSchemaAddress_head schema
      rw [same] at hSchema
      change (octets (transferAddress root j i)).head? = some 33 at hSchema
      rw [hTransfer] at hSchema
      contradiction
    · have block := (registeredSchema_ne_xmd_keys (registeredSchemaAddress schema) (bytes []) _
        (registeredSchemaAddress_tail schema last) (by decide :
          0 < (deviceFieldDST 1).size ∧ (deviceFieldDST 1).size < 256)).2
      exact (block seed.val 1 same.symm).elim
    · have block := (registeredSchema_ne_xmd_keys (registeredSchemaAddress schema) (bytes []) _
        (registeredSchemaAddress_tail schema last) (by decide :
          0 < (deviceFieldDST 2).size ∧ (deviceFieldDST 2).size < 256)).2
      exact (block seed.val 1 same.symm).elim

end DeviceBinding.SharedShaReplay

#print axioms DeviceBinding.SharedShaReplay.registeredSchema_router_misses
