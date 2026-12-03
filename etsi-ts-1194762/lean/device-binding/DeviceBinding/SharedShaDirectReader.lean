-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayAddresses

/-! # Reading typed SHA requests from the device's physical byte keys -/
namespace DeviceBinding.SharedShaReplay

set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

private def littleNat : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * littleNat rest

/-- Big-endian integer read by the routing layer, with all bytes consumed. -/
def readBigNat (bytes : ByteArray) : Nat := littleNat bytes.data.toList.reverse

private theorem be_succ (n x : Nat) : (be (n+1) x).data.toList =
    (be n (x >>> 8)).data.toList ++ [UInt8.ofNat x] := by
  simp only [be, Array.toList_ofFn, List.ofFn_succ', Fin.val_castSucc, Fin.val_last]
  simp only [List.concat_eq_append, Nat.add_sub_cancel, Nat.sub_self, Nat.mul_zero,
    Nat.shiftRight_zero, List.append_cancel_right_eq]
  apply congrArg List.ofFn
  funext j
  rw [← Nat.shiftRight_add]
  congr 2
  have := j.isLt
  omega

theorem readBigNat_be (n x : Nat) (fits : x < 256 ^ n) : readBigNat (be n x) = x := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using fits
    subst x
    rfl
  | succ n ih =>
    have shift : x >>> 8 = x / 256 := by rw [Nat.shiftRight_eq_div_pow]
    have small : x >>> 8 < 256 ^ n := by
      rw [shift, Nat.div_lt_iff_lt_mul (by decide)]
      simpa only [Nat.pow_succ] using fits
    unfold readBigNat
    rw [be_succ, List.reverse_append]
    change (UInt8.ofNat x).toNat + 256 * readBigNat (be n (x >>> 8)) = x
    rw [ih _ small, shift, UInt8.toNat_ofNat']
    exact Nat.mod_add_div x 256


private def frameWords (shape : List (String × Nat)) (input : List UInt8) : List ByteArray :=
  match shape with
  | [] => []
  | (name, width) :: more =>
    let bytes := input.drop (1 + name.toUTF8.size + 4)
    ⟨(bytes.take width).toArray⟩ :: frameWords more (bytes.drop width)

private def encodedBody : List (String × ByteArray) → List UInt8
  | [] => []
  | (name, val) :: more =>
    let header := be 1 name.toUTF8.size ++ name.toUTF8 ++ be 4 val.size
    header.data.toList ++ val.data.toList ++ encodedBody more

private def fieldShape (fields : List (String × ByteArray)) : List (String × Nat) :=
  fields.map fun (name,val) => (name,val.size)

private theorem body_fold (fields : List (String × ByteArray)) (acc : ByteArray) :
    (fields.foldl appendField acc).data.toList = acc.data.toList ++ encodedBody fields := by
  induction fields generalizing acc with
  | nil => simp [encodedBody]
  | cons head more ih =>
    obtain ⟨name,val⟩ := head
    simp only [List.foldl_cons, ih, appendField, encodedBody, ByteArray.data_append,
      Array.toList_append, List.append_assoc]

private theorem frameWords_body (fields : List (String × ByteArray)) :
    frameWords (fieldShape fields) (encodedBody fields) = fields.map Prod.snd := by
  induction fields with
  | nil => rfl
  | cons head more ih =>
    obtain ⟨name,val⟩ := head
    let hdr := be 1 name.toUTF8.size ++ name.toUTF8 ++ be 4 val.size
    have length : hdr.data.toList.length = 1 + name.toUTF8.size + 4 := by
      change hdr.size = _
      simp only [hdr, ByteArray.size_append, be_size]
    change (⟨((((hdr.data.toList ++ val.data.toList ++ encodedBody more).drop _).take val.size).toArray)⟩ ::
      frameWords (fieldShape more) (((hdr.data.toList ++ val.data.toList ++ encodedBody more).drop _).drop val.size)) = _
    rw [List.append_assoc, List.drop_left' length, List.take_left' (by rfl), List.drop_left' (by rfl), ih]
    rfl

/-- Read fixed-width value windows through the Annex's actual TLV layout.
The public role readers re-encode before recognizing a typed query. -/
def readFrameWords (dst : ByteArray) (shape : List (String × Nat)) (key : ByteArray) : List ByteArray :=
  frameWords shape (key.data.toList.drop (1+dst.size))

theorem readFrameWords_frame (dst : ByteArray) (fields : List (String × ByteArray)) :
    readFrameWords dst (fields.map fun (name,val) => (name,val.size)) (frame dst fields) =
      fields.map Prod.snd := by
  rw [readFrameWords, frame, body_fold, List.drop_left']
  · exact frameWords_body fields
  · change (be 1 dst.size ++ dst).size = _
    simp only [ByteArray.size_append, be_size]

private def digestFromBE (bytes : ByteArray) : BindingDigest :=
  ⟨readBigNat bytes % (2 ^ 256), Nat.mod_lt _ (by positivity)⟩

private theorem digestFromBE_be (d : BindingDigest) : digestFromBE (be 32 d.val) = d := by
  apply Fin.ext
  unfold digestFromBE
  have width : 256 ^ 32 = 2 ^ 256 := by decide
  change readBigNat (be 32 d.val) % (2 ^ 256) = d.val
  have hd : d.val < 256 ^ 32 := by rw [width]; exact d.isLt
  rw [readBigNat_be _ _ hd, Nat.mod_eq_of_lt d.isLt]

abbrev TransferKey (limbs reps : Nat) := BindingDigest × (Fin limbs × Fin reps)

private def decodeTransfer (limbs reps : Nat) (key : ByteArray) : Option (TransferKey limbs reps) :=
  match readFrameWords (deviceDST "transfer-challenge") [("M",32), ("i",2)] key with
  | [digest, row] =>
    let i := readBigNat row
    if hi : i < limbs * reps then
      some (digestFromBE digest, finProdFinEquiv.symm (⟨i, hi⟩ : Fin (limbs * reps)))
    else none
  | _ => none

private def checkedKey {α : Type} (decode : ByteArray → Option α) (encode : α → ByteArray)
    (key : ByteArray) : Option α := do
  let site ← decode key
  if key = encode site then some site else none

private theorem checkedKey_spec {α : Type} (decode : ByteArray → Option α) (encode : α → ByteArray)
    (roundTrip : ∀ a, decode (encode a) = some a) (key : ByteArray) (a : α) :
    checkedKey decode encode key = some a ↔ key = encode a := by
  constructor
  · intro h
    unfold checkedKey at h
    obtain ⟨site, _, hs⟩ := Option.bind_eq_some_iff.mp h
    split at hs
    next he => simpa only [Option.some.inj hs] using he
    next => cases hs
  · rintro rfl
    simp [checkedKey, roundTrip]

/-- The SHA address reader returns a transfer query only after checking the
complete physical byte string, including DST, labels and both lengths. -/
def readTransfer (limbs reps : Nat) (key : ByteArray) : Option (TransferKey limbs reps) :=
  checkedKey (decodeTransfer limbs reps) (fun site => transferAddress site.1 site.2.1 site.2.2) key

private theorem decodeTransfer_address {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (d : BindingDigest) (j : Fin limbs) (t : Fin reps) :
    decodeTransfer limbs reps (transferAddress d j t) = some (d,(j,t)) := by
  let i := transferDerivationIndex j t
  let fields := [("M", be 32 d.val), ("i", be 2 i.val)]
  have shape : fields.map (fun (name,val) => (name,val.size)) = [("M",32),("i",2)] := by
    simp [fields, be_size]
  have hw := readFrameWords_frame (deviceDST "transfer-challenge") fields
  rw [shape] at hw
  have encoded : transferAddress d j t = frame (deviceDST "transfer-challenge") fields := rfl
  rw [encoded]
  unfold decodeTransfer
  rw [hw]
  simp only [fields, List.map_cons, List.map_nil, digestFromBE_be]
  rw [readBigNat_be 2 i.val (by exact i.isLt.trans_le fits)]
  rw [dite_eq_left i.isLt]
  change some (d, finProdFinEquiv.symm (finProdFinEquiv (j,t))) = _
  rw [Equiv.symm_apply_apply]

theorem readTransfer_spec {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (key : ByteArray) (d : BindingDigest) (j : Fin limbs) (t : Fin reps) :
    readTransfer limbs reps key = some (d,(j,t)) ↔ key = transferAddress d j t :=
  checkedKey_spec _ _ (fun site => decodeTransfer_address fits site.1 site.2.1 site.2.2) _ _

private def packedField {n : Nat} (f : Fin n → Fin 256) : ByteArray :=
  ⟨Array.ofFn fun i => UInt8.ofFin (f i)⟩

private def fieldAt (n : Nat) (val : ByteArray) (i : Fin n) : Fin 256 := (val.data[i.val]?.getD 0).toFin

private theorem fieldAt_pack {n : Nat} (f : Fin n → Fin 256) :
    fieldAt n (packedField f) = f := by
  funext i
  simp [fieldAt, packedField, i.isLt]

private theorem packedField_size {n : Nat} (f : Fin n → Fin 256) : (packedField f).size = n := by
  simp [packedField, ByteArray.size]

abbrev BindingKey (limbs reps : Nat) := BindingDigest × BindingTail limbs reps

private def bindingShape (limbs reps : Nat) : List (String × Nat) :=
  [("message_digest",32), ("K",33), ("transfer_announcements",81*limbs*reps),
   ("on_curve_first",297), ("link_first",396), ("sm_first_messages",462*128)]

private def decodeBinding (limbs reps : Nat) (key : ByteArray) : Option (BindingKey limbs reps) :=
  match readFrameWords (deviceDST "hashed-binding-challenge") (bindingShape limbs reps) key with
  | [digest, k, tr, oc, link, sm] =>
    some (digestFromBE digest, fieldAt 33 k, fieldAt (81*limbs*reps) tr, fieldAt 297 oc,
      fieldAt 396 link, fieldAt (462*128) sm)
  | _ => none

/-- Recognize the registered outer SHA query, including all five parts of
the binding tail and the digest of the original device message. -/
def readBinding (limbs reps : Nat) (key : ByteArray) : Option (BindingKey limbs reps) :=
  checkedKey (decodeBinding limbs reps) (fun site => bindingAddress site.1 (BindingTail.toBytes limbs reps site.2)) key

private theorem decodeBinding_address {limbs reps : Nat} (d : BindingDigest) (tail : BindingTail limbs reps) :
    decodeBinding limbs reps (bindingAddress d (BindingTail.toBytes limbs reps tail)) = some (d,tail) := by
  obtain ⟨k, tr, oc, link, sm⟩ := tail
  let fields := [("message_digest", be 32 d.val), ("K", packedField k), ("transfer_announcements", packedField tr),
    ("on_curve_first", packedField oc), ("link_first", packedField link), ("sm_first_messages", packedField sm)]
  have he : bindingAddress d (BindingTail.toBytes limbs reps (k,tr,oc,link,sm)) =
      frame (deviceDST "hashed-binding-challenge") fields := rfl
  have shape : fields.map (fun (name,val) => (name,val.size)) = bindingShape limbs reps := by
    simp [fields, bindingShape, be_size, packedField_size]
  have hw := readFrameWords_frame (deviceDST "hashed-binding-challenge") fields
  rw [shape] at hw
  rw [he, decodeBinding, hw]
  simp only [fields, List.map_cons, List.map_nil, digestFromBE_be, fieldAt_pack]

theorem readBinding_spec {limbs reps : Nat} (key : ByteArray) (d : BindingDigest) (tail : BindingTail limbs reps) :
    readBinding limbs reps key = some (d,tail) ↔ key = bindingAddress d (BindingTail.toBytes limbs reps tail) :=
  checkedKey_spec _ _ (fun site => decodeBinding_address site.1 site.2) _ _

end DeviceBinding.SharedShaReplay
