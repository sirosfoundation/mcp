-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigestNative
import DeviceBinding.SharedShaXmd

namespace DeviceBinding.SharedShaReplay

open SharedShaXmd

private def be (n value : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin n => UInt8.ofNat (value >>> (8 * (n - 1 - i.val)))⟩

private def frame (dst : ByteArray) (fields : List (String × ByteArray)) : ByteArray :=
  fields.foldl (fun acc (name, value) =>
    let label := name.toUTF8
    acc ++ be 1 label.size ++ label ++ be 4 value.size ++ value) (be 1 dst.size ++ dst)

private def deviceDST (suffix : String) : ByteArray :=
  ("ETSI-TS-119-476-2/BBS-CD/1/ecdsa-pop/" ++ suffix).toUTF8

/-- The registered device field-XMD domains, in on-curve, link, PA order. -/
def deviceFieldDST : Fin 3 → ByteArray :=
  Fin.cases (deviceDST "on-curve-challenge-h2f")
    (Fin.cases (deviceDST "link-challenge-h2f") (fun _ => deviceDST "pa-challenge-h2f"))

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

private def digestFields (digest : BindingDigest) : List (String × ByteArray) :=
  [("M", be 32 digest.val)]

/-- Public byte inputs in A.7.2.8. The verifier calls the PA addresses only in
the separate-PA profile. -/
def derivationAddress {limbs reps : Nat} (digest : BindingDigest) :
    DeviceDerivationAddress limbs reps → DerivationCall
  | .inl (j, t) => .sha256 (frame (deviceDST "transfer-challenge")
      (digestFields digest ++ [("i", be 2 (transferDerivationIndex j t).val)]))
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

end DeviceBinding.SharedShaReplay
