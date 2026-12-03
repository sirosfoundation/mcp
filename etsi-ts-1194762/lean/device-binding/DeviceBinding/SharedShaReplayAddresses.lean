-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigestNative
import DeviceBinding.SharedShaXmd

namespace DeviceBinding.SharedShaReplay

open SharedShaXmd

def be (n value : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin n => UInt8.ofNat (value >>> (8 * (n - 1 - i.val)))⟩

theorem be_size (n value : Nat) : (be n value).size = n := by
  simp [be, ByteArray.size]

def appendField (acc : ByteArray) (field : String × ByteArray) : ByteArray :=
  let label := field.1.toUTF8
  let value := field.2
  acc ++ be 1 label.size ++ label ++ be 4 value.size ++ value

def frame (dst : ByteArray) (fields : List (String × ByteArray)) : ByteArray :=
  fields.foldl appendField (be 1 dst.size ++ dst)

theorem appendField_size (acc : ByteArray) (field : String × ByteArray) :
    (appendField acc field).size = acc.size + 5 + field.1.toUTF8.size + field.2.size := by
  simp only [appendField, ByteArray.size_append, be_size]
  omega

private theorem fields_size_lower (fields : List (String × ByteArray)) (init : ByteArray) :
    init.size ≤ (fields.foldl appendField init).size := by
  induction fields generalizing init with
  | nil => exact le_rfl
  | cons field rem ih =>
    exact (by rw [appendField_size]; omega : init.size ≤ (appendField init field).size).trans (ih _)

private theorem append_head (left right : ByteArray) (head : UInt8) (h : left.data.toList.head? = some head) :
    (left ++ right).data.toList.head? = some head := by
  rw [ByteArray.data_append, Array.toList_append, List.head?_append_of_ne_nil]
  · exact h
  · intro hn
    simp [hn] at h

private theorem fields_head (fields : List (String × ByteArray)) (init : ByteArray) (head : UInt8)
    (h : init.data.toList.head? = some head) :
    (fields.foldl appendField init).data.toList.head? = some head := by
  induction fields generalizing init with
  | nil => exact h
  | cons field rem ih =>
    apply ih
    unfold appendField
    repeat apply append_head
    exact h

private theorem b0_head (msg dst : ByteArray) : (b0Key msg dst).data.toList.head? = some 0 := by
  unfold b0Key
  repeat apply append_head
  decide

def deviceDST (suffix : String) : ByteArray :=
  ("ETSI-TS-119-476-2/BBS-CD/1/ecdsa-pop/" ++ suffix).toUTF8

/-- The registered device field-XMD domains, in on-curve, link, PA order. -/
def deviceFieldDST : Fin 3 → ByteArray :=
  Fin.cases (deviceDST "on-curve-challenge-h2f")
    (Fin.cases (deviceDST "link-challenge-h2f") (fun _ => deviceDST "pa-challenge-h2f"))

/-- A.7.2.6 unsigned device signing message, before its SHA-256 digest. -/
def deviceMessageAddress (statement nonce holderNonce : ByteArray) : ByteArray :=
  frame (deviceDST "device-message") [("statement", statement), ("nv", nonce), ("nh", holderNonce)]

theorem deviceMessageAddress_size (statement nonce holderNonce : ByteArray) :
    (deviceMessageAddress statement nonce holderNonce).size = 80 + statement.size + nonce.size + holderNonce.size := by
  simp only [deviceMessageAddress, frame, List.foldl_cons, List.foldl_nil, appendField_size,
    ByteArray.size_append, be_size]
  change 1 + 51 + 5 + 9 + statement.size + 5 + 2 + nonce.size + 5 + 2 + holderNonce.size = _
  omega

private theorem deviceMessageAddress_head (statement nonce holderNonce : ByteArray) :
    (deviceMessageAddress statement nonce holderNonce).data.toList.head? = some 51 := fields_head _ _ _ (by decide)

theorem deviceMessageAddress_ne_b0 (statement nonce holderNonce msg dst : ByteArray) :
    deviceMessageAddress statement nonce holderNonce ≠ b0Key msg dst := by
  have hl := deviceMessageAddress_head statement nonce holderNonce
  intro he
  rw [he, b0_head] at hl
  contradiction

/-- SHA-256 input for the binding challenge. The inner digest is supplied as
the actual 32-octet word read for the unsigned device message. -/
def bindingAddress (digest : BindingDigest) (tail : DeviceBindingTailBytes) : ByteArray :=
  frame (deviceDST "hashed-binding-challenge")
    [("message_digest", be 32 digest.val), ("K", tail.noncePoint),
      ("transfer_announcements", tail.transfers), ("on_curve_first", tail.onCurve),
      ("link_first", tail.link), ("sm_first_messages", tail.scalarMultiplication)]

/-- Primitive operation associated with a device challenge address. -/
inductive DerivationCall where
  | sha256 (bytes : ByteArray)
  | shake128 (bytes : ByteArray)
  | xmd (bytes dst : ByteArray)

def digestFields (digest : BindingDigest) : List (String × ByteArray) :=
  [("M", be 32 digest.val)]

/-- SHA input of one transfer entry, in limb-major order. -/
def transferAddress {limbs reps : Nat} (digest : BindingDigest) (j : Fin limbs) (t : Fin reps) : ByteArray :=
  frame (deviceDST "transfer-challenge")
    (digestFields digest ++ [("i", be 2 (transferDerivationIndex j t).val)])

/-- The first field of the binding frame alone ends at octet 113. -/
theorem bindingAddress_size_lower (digest : BindingDigest) (tail : DeviceBindingTailBytes) :
    113 ≤ (bindingAddress digest tail).size := by
  unfold bindingAddress frame
  rw [List.foldl_cons]
  refine le_trans ?_ (fields_size_lower _ _)
  simp only [appendField_size, ByteArray.size_append, be_size]
  decide

/-- The transfer hash input has 102 octets for every message and row. -/
theorem transferAddress_size {limbs reps : Nat} (digest : BindingDigest) (j : Fin limbs) (t : Fin reps) :
    (transferAddress digest j t).size = 102 := by
  simp only [transferAddress, frame, digestFields, List.cons_append, List.nil_append,
    List.foldl_cons, List.foldl_nil, appendField_size, ByteArray.size_append, be_size]
  decide

theorem bindingAddress_ne_transferAddress {limbs reps : Nat} (digest root : BindingDigest)
    (tail : DeviceBindingTailBytes) (j : Fin limbs) (t : Fin reps) :
    bindingAddress digest tail ≠ transferAddress root j t := by
  intro he
  have hl := bindingAddress_size_lower digest tail
  rw [he, transferAddress_size] at hl
  omega

/-- A binding preimage starts with the nonzero transcript DST length; an XMD
first block starts with zero. Public clients can still query either address. -/
theorem bindingAddress_ne_b0 (digest : BindingDigest) (tail : DeviceBindingTailBytes) (msg dst : ByteArray) :
    bindingAddress digest tail ≠ b0Key msg dst := by
  have hl : (bindingAddress digest tail).data.toList.head? = some 61 := fields_head _ _ _ (by decide)
  intro he
  rw [he, b0_head] at hl
  contradiction

theorem transferAddress_ne_b0 {limbs reps : Nat} (digest : BindingDigest) (j : Fin limbs) (t : Fin reps)
    (msg dst : ByteArray) : transferAddress digest j t ≠ b0Key msg dst := by
  have hl : (transferAddress digest j t).data.toList.head? = some 55 := fields_head _ _ _ (by decide)
  intro he
  rw [he, b0_head] at hl
  contradiction

theorem deviceMessageAddress_ne_binding (statement nonce holderNonce : ByteArray)
    (digest : BindingDigest) (tail : DeviceBindingTailBytes) :
    deviceMessageAddress statement nonce holderNonce ≠ bindingAddress digest tail := by
  have hm := deviceMessageAddress_head statement nonce holderNonce
  have hb : (bindingAddress digest tail).data.toList.head? = some 61 := fields_head _ _ _ (by decide)
  intro he
  rw [he, hb] at hm
  contradiction

theorem deviceMessageAddress_ne_transfer {limbs reps : Nat} (statement nonce holderNonce : ByteArray)
    (digest : BindingDigest) (j : Fin limbs) (t : Fin reps) :
    deviceMessageAddress statement nonce holderNonce ≠ transferAddress digest j t := by
  have hm := deviceMessageAddress_head statement nonce holderNonce
  have ht : (transferAddress digest j t).data.toList.head? = some 55 := fields_head _ _ _ (by decide)
  intro he
  rw [he, ht] at hm
  contradiction

/-- Public byte inputs in A.7.2.8. The verifier calls the PA addresses only in
the separate-PA profile. -/
def derivationAddress {limbs reps : Nat} (digest : BindingDigest) :
    DeviceDerivationAddress limbs reps → DerivationCall
  | .inl (j, t) => .sha256 (transferAddress digest j t)
  | .inr (.inl ()) =>
      .xmd (frame (deviceDST "on-curve-challenge") (digestFields digest)) (deviceFieldDST 0)
  | .inr (.inr (.inl ())) =>
      .xmd (frame (deviceDST "link-challenge") (digestFields digest)) (deviceFieldDST 1)
  | .inr (.inr (.inr (.inl ()))) => .shake128 (frame (deviceDST "sm-bits") (digestFields digest))
  | .inr (.inr (.inr (.inr i))) => .xmd
      (frame (deviceDST "pa-challenge") (digestFields digest ++ [("round", be 2 i.val)]))
      (deviceFieldDST 2)

/-- Insert a primitive word into the most significant bits of the existing
384-bit verifier representation. The unused low bits are set to zero. -/
def prefixWord {n : Nat} (h : n ≤ 384) (word : Fin (2 ^ n)) : FieldWord :=
  (splitRawWord n h).symm (word, 0)

@[simp] theorem prefixWord_read {n : Nat} (h : n ≤ 384) (word : Fin (2 ^ n)) :
    (splitRawWord n h (prefixWord h word)).1 = word := by
  simp [prefixWord]

/-- The native transfer challenge is precisely the high `bits` of the
physical 256-bit reply at its registered address. -/
theorem transferPrefix_value (bits : Nat) (h : bits ≤ 256) (word : BindingDigest) :
    ((splitRawWord bits (by omega) (prefixWord (by decide : 256 ≤ 384) word)).1).val =
      word.val / 2 ^ (256 - bits) := by
  rw [splitRawWord_transfer_prefix bits h]
  have hr := congrArg Fin.val (prefixWord_read (by decide : 256 ≤ 384) word)
  rw [splitRawWord_prefix_val] at hr
  exact congrArg (fun x : Nat => x / 2 ^ (256 - bits)) hr

end DeviceBinding.SharedShaReplay
