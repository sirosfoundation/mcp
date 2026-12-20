-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AcceptedBindingTail
import DeviceBinding.InnerDigestRegisteredLazy

/-! # Reconstructing the device binding hash input from accepted wire fields

The native shared-digest game takes a fixed-size vector at each of its five
tail fields. Successful parsing of the wire proof determines these sizes and
recovers the exact original bytes, including every transfer and curve point.
-/

namespace DeviceBinding.AcceptedTranscript

set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private theorem fixedWidth {α : Type} {chunks : List (List α)} {width : Nat}
    (h : ∀ word ∈ chunks, word.length = width) : chunks.flatten.length = width * chunks.length := by
  induction chunks with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatten_cons, List.length_append, h w (by simp), ih (fun word hw => h word (by simp [hw]))]
    simp [Nat.mul_add, Nat.add_comm]

private theorem readSize {α : Type} {decode : Octets → Option α} {width count : Nat}
    {input : ByteArray} {vec : Fin count → α} (h : readVector decode width count (octets input) = some vec) :
    input.size = width * count := by
  obtain ⟨words, len, join, sizes, _⟩ := readVector_provenance h
  have eq := fixedWidth sizes
  rw [join, len] at eq
  change input.data.toList.length = width * count at eq
  rw [Array.length_toList] at eq
  exact eq

private def fieldAt {n : Nat} (raw : ByteArray) (h : raw.size = n) (i : Fin n) : Fin 256 :=
  (raw.data[i.val]'(h ▸ i.isLt)).toFin

private theorem fieldAt_bytes {raw : ByteArray} {n : Nat} (h : raw.size = n) :
    (⟨Array.ofFn (fun i => UInt8.ofFin (fieldAt raw h i))⟩ : ByteArray) = raw := by
  cases raw with
  | mk data =>
    congr 1
    apply Array.ext
    · simpa [ByteArray.size] using h.symm
    · intro i ha hb
      simp [fieldAt]

private theorem sameTail {x y : DeviceBindingTailBytes} (hk : x.noncePoint = y.noncePoint)
    (ht : x.transfers = y.transfers) (ho : x.onCurve = y.onCurve) (hl : x.link = y.link)
    (hs : x.scalarMultiplication = y.scalarMultiplication) : x = y := by
  cases x
  cases y
  simp_all

/-- Every checked binding tail has one exact representation in the hash port.
No injectivity or canonical re-encoding assumption for the point codecs is
needed for this equality of octets. -/
theorem wireTail_digest_preimage {G1 Tom : Type} {limbs reps : Nat}
    {decodeG1 : ByteArray → Option G1} {decodeTom : ByteArray → Option Tom}
    {raw : DeviceBindingTailBytes} {checked : DeviceAnnouncementTail G1 Tom limbs reps}
    (h : readBindingTail readP256Compressed decodeG1 decodeTom raw = some checked) :
    ∃! tail : BindingTail limbs reps, BindingTail.toBytes limbs reps tail = raw := by
  obtain ⟨points, hread, _⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hk, _, htr, hoc, hl, hsm⟩ := readBindingTailPoints_provenance hread
  have trans : raw.transfers.size = 81 * limbs * reps := by simpa [Nat.mul_assoc] using readSize htr
  let t : BindingTail limbs reps := (fieldAt raw.noncePoint hk, fieldAt raw.transfers trans,
    fieldAt raw.onCurve (readSize hoc), fieldAt raw.link (readSize hl), fieldAt raw.scalarMultiplication (readSize hsm))
  have rawEq : BindingTail.toBytes limbs reps t = raw := by
    apply sameTail <;> apply fieldAt_bytes
  exact ⟨t, rawEq, fun other eq => (BindingTail.toBytes limbs reps).injective (eq.trans rawEq.symm)⟩

end DeviceBinding.AcceptedTranscript
