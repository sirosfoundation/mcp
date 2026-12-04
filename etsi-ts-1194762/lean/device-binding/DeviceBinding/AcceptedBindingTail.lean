-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedSec1

namespace DeviceBinding.AcceptedTranscript

set_option maxRecDepth 1024
set_option exponentiation.threshold 1024

private def p256RecoveryCandidate (tag : UInt8) (x : TomScalar) : Nat :=
  let value := x ^ 3 - 3 * x + p256B
  let root := Nat.powMod value.val ((tomOrder + 1) / 4) tomOrder
  if root % 2 = tag.toNat - 2 then root else tomOrder - root

/-- A.7.2.3 compressed finite P-256 point. The tag selects the square
    root of the correct parity. The curve equation is checked before the
    point is admitted at the Lean group type. -/
def readP256Compressed (input : ByteArray) : Option P256Point :=
  match octets input with
  | [] => none
  | tag :: xOctets =>
      if xOctets.length ≠ 32 ∨ (tag ≠ 2 ∧ tag ≠ 3) then none else
      let xNat := unsigned xOctets
      if xNat ≥ tomOrder then none else
      let x : TomScalar := xNat
      let yNat := p256RecoveryCandidate tag x
      if yNat ≥ tomOrder ∨ yNat % 2 ≠ tag.toNat - 2 then none else
      let y : TomScalar := yNat
      if h : y ^ 2 = x ^ 3 - 3 * x + p256B then some (p256PointOfEquation x y h) else none

/-- The nonce point retains the precise big-endian x-coordinate and tag parity. -/
theorem readP256Compressed_sound {input : ByteArray} {point : P256Point}
    (h : readP256Compressed input = some point) :
    ∃ (tag : UInt8) (xOctets : Octets) (y : Nat), octets input = tag :: xOctets ∧
      xOctets.length = 32 ∧ (tag = 2 ∨ tag = 3) ∧
      unsigned xOctets < tomOrder ∧ y < tomOrder ∧ y % 2 = tag.toNat - 2 ∧
      p256CanonicalCoordinates point = some (unsigned xOctets, y) := by
  cases hs : octets input with
  | nil => simp [readP256Compressed, hs] at h
  | cons tag xs =>
    simp only [readP256Compressed, hs] at h
    split at h
    next => cases h
    next hlen =>
      split at h
      next => cases h
      next hx =>
        split at h
        next => cases h
        next hy =>
          split at h
          next heq =>
            obtain ⟨hl, htag⟩ := not_or.mp hlen
            obtain ⟨hy, hparity⟩ := not_or.mp hy
            have htags : tag = 2 ∨ tag = 3 := by
              by_cases htwo : tag = 2
              · exact .inl htwo
              · exact .inr (not_ne_iff.mp (fun hthree => htag ⟨htwo, hthree⟩))
            refine ⟨tag, xs, _, rfl, not_ne_iff.mp hl, htags, Nat.lt_of_not_ge hx,
              Nat.lt_of_not_ge hy, not_ne_iff.mp hparity, ?_⟩
            rw [← Option.some.inj h]
            simp only [p256PointOfEquation, p256CanonicalCoordinates,
              ZMod.val_natCast_of_lt (Nat.lt_of_not_ge hx), ZMod.val_natCast_of_lt (Nat.lt_of_not_ge hy)]
          next => cases h

/-- The nonce reader recovers a finite P-256 point from its canonical
    A.7.2.3 word with tag 02 or 03. -/
theorem readP256Compressed_frame (x y : TomScalar) (h : y ^ 2 = x ^ 3 - 3 * x + p256B) :
    readP256Compressed (frameSec1Finite x.val y.val) = some (p256PointOfEquation x y h) := by
  let tag := UInt8.ofNat (2 + y.val % 2)
  have hWord : octets (frameSec1Finite x.val y.val) = tag :: frameUint 32 x.val := by
    simp [frameSec1Finite, tag, bytes, octets]
  have hTag : ¬ (tag ≠ 2 ∧ tag ≠ 3) := by
    rcases sec1Tag_valid y.val with hTwo | hThree
    · exact fun hz => hz.1 hTwo
    · exact fun hz => hz.2 hThree
  have hParity : tag.toNat - 2 = y.val % 2 := by
    rw [sec1Tag_toNat]
    omega
  have hFit : x.val < 256 ^ 32 := x.val_lt.trans (by decide : tomOrder < 256 ^ 32)
  have hRecovery : p256RecoveryCandidate tag x = y.val := by
    simpa only [p256RecoveryCandidate, ← h, hParity] using
      (sec1RootOfSquare (by decide : tomOrder % 4 = 3) y).2
  unfold readP256Compressed
  rw [hWord]
  simp only [frameUint_length, ne_self_iff_false, false_or, hTag, ite_false,
    unsigned_frameUint _ _ hFit, x.val_lt.not_ge, ZMod.natCast_zmod_val, hRecovery,
    y.val_lt.not_ge, hParity, h, dite_true]

/-- The P-256 nonce reader accepts the original canonical word of admitted
    finite integer coordinates satisfying the P-256 residue equation. -/
theorem readP256Compressed_of_residue {x y : Nat} (hx : x < tomOrder) (hy : y < tomOrder)
    (h : ((y : Int) ^ 2) % (tomOrder : Int) =
      ((x : Int) ^ 3 - 3 * x + (p256BInteger : Int)) % (tomOrder : Int)) :
    ∃ point, readP256Compressed (frameSec1Finite x y) = some point ∧
      p256CanonicalCoordinates point = some (x, y) := by
  have he : (y : TomScalar) ^ 2 = (x : TomScalar) ^ 3 - 3 * x + p256B :=
    sec1Equation_of_residue h
  have hr := readP256Compressed_frame (x : TomScalar) (y : TomScalar) he
  rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hr
  exact ⟨_, hr, by
    simp only [p256PointOfEquation, p256CanonicalCoordinates, ZMod.val_natCast_of_lt hx,
      ZMod.val_natCast_of_lt hy]⟩

/-- A finite point's canonical coordinates determine exactly what the
    original nonce word reader returns. -/
theorem readP256Compressed_of_coordinates {point : P256Point} {x y : Nat}
    (h : p256CanonicalCoordinates point = some (x, y)) :
    readP256Compressed (frameSec1Finite x y) = some point := by
  cases point with
  | zero => cases h
  | some px py hp =>
    have hXY := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl, rfl⟩ := hXY
    have he := (p256Curve.equation_iff px py).mp hp.1
    change py ^ 2 + 0 * px * py + 0 * py = px ^ 3 + 0 * px ^ 2 + (-3) * px + p256B at he
    have hEq : py ^ 2 = px ^ 3 - 3 * px + p256B := by
      simpa only [zero_mul, add_zero, neg_mul, sub_eq_add_neg] using he
    exact readP256Compressed_frame px py hEq

structure BindingTailPoints (G1 Tom : Type) (limbs reps : Nat) where
  noncePoint : P256Point
  transfers : Fin (limbs * reps) → G1 × Tom
  onCurve : Fin 9 → Tom
  link : Fin 12 → Tom
  scalarMultiplication : SMRound → Fin 14 → Tom

def readTransferAnnouncement {G1 Tom : Type} (decodeG1 : ByteArray → Option G1)
    (decodeTom : ByteArray → Option Tom) (word : Octets) : Option (G1 × Tom) := do
  let g ← decodeG1 (bytes (word.take 48))
  let t ← decodeTom (bytes (word.drop 48))
  pure (g, t)

/-- Read the original octets in the five retained binding fields. The point
    codecs only receive their individual fixed-width encodings. -/
def readBindingTailPoints {G1 Tom : Type} {limbs reps : Nat}
    (decodeP256 : ByteArray → Option P256Point) (decodeG1 : ByteArray → Option G1)
    (decodeTom : ByteArray → Option Tom) (tail : DeviceBindingTailBytes) :
    Option (BindingTailPoints G1 Tom limbs reps) := do
  if tail.noncePoint.size ≠ 33 then none else
  let k ← decodeP256 tail.noncePoint
  let transfer ← readVector (readTransferAnnouncement decodeG1 decodeTom) 81 (limbs * reps) (octets tail.transfers)
  let tom := fun word => decodeTom (bytes word)
  let oc ← readVector tom 33 9 (octets tail.onCurve)
  let link ← readVector tom 33 12 (octets tail.link)
  let sm ← readVector (readVector tom 33 14) 462 128 (octets tail.scalarMultiplication)
  pure ⟨k, transfer, oc, link, sm⟩

private def tailPA {Tom : Type} (points : Fin 10 → Tom) : PAAnnouncement Tom :=
  ⟨points 0, points 1, points 2, points 3, points 4, points 5, points 6, points 7, points 8, points 9⟩

/-- Rebuild the first messages in verifier order. Transfer rows are limb-major;
    each scalar multiplication row starts with the two point commitments. -/
def BindingTailPoints.announcements {G1 Tom : Type} {limbs reps : Nat}
    (p : BindingTailPoints G1 Tom limbs reps) : DeviceAnnouncementTail G1 Tom limbs reps where
  noncePoint := p.noncePoint
  transferG1 j i := (p.transfers (finProdFinEquiv (j, i))).1
  transferTom j i := (p.transfers (finProdFinEquiv (j, i))).2
  onCurve := ⟨p.onCurve 0, p.onCurve 1, p.onCurve 2, fun i => p.onCurve (i.natAdd 3)⟩
  linkedPoint := (p.link 0, p.link 1)
  link := tailPA (fun i => p.link (i.natAdd 2))
  sm r :=
    let t := p.scalarMultiplication r
    ⟨(t 0, t 1), (t 2, t 3), tailPA (fun i => t (i.natAdd 4))⟩

def readBindingTail {G1 Tom : Type} {limbs reps : Nat}
    (decodeP256 : ByteArray → Option P256Point) (decodeG1 : ByteArray → Option G1)
    (decodeTom : ByteArray → Option Tom) (tail : DeviceBindingTailBytes) :
    Option (DeviceAnnouncementTail G1 Tom limbs reps) :=
  (readBindingTailPoints decodeP256 decodeG1 decodeTom tail).map BindingTailPoints.announcements

/-- Every retained tail block is read by its group codec. The first messages
    are determined by these bytes independently of the responses. -/
theorem readBindingTailPoints_provenance {G1 Tom : Type} {limbs reps : Nat}
    {decodeP256 : ByteArray → Option P256Point} {decodeG1 : ByteArray → Option G1}
    {decodeTom : ByteArray → Option Tom} {tail : DeviceBindingTailBytes}
    {points : BindingTailPoints G1 Tom limbs reps}
    (h : readBindingTailPoints decodeP256 decodeG1 decodeTom tail = some points) :
    tail.noncePoint.size = 33 ∧ decodeP256 tail.noncePoint = some points.noncePoint ∧
      readVector (readTransferAnnouncement decodeG1 decodeTom) 81 (limbs * reps) (octets tail.transfers) =
        some points.transfers ∧
      readVector (fun word => decodeTom (bytes word)) 33 9 (octets tail.onCurve) = some points.onCurve ∧
      readVector (fun word => decodeTom (bytes word)) 33 12 (octets tail.link) = some points.link ∧
      readVector (readVector (fun word => decodeTom (bytes word)) 33 14) 462 128
        (octets tail.scalarMultiplication) = some points.scalarMultiplication := by
  unfold readBindingTailPoints at h
  split at h
  next => cases h
  next hwidth =>
    obtain ⟨k, hk, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨transfer, htr, hrest⟩ := Option.bind_eq_some_iff.mp hrest
    obtain ⟨oc, hoc, hrest⟩ := Option.bind_eq_some_iff.mp hrest
    obtain ⟨link, hlink, hrest⟩ := Option.bind_eq_some_iff.mp hrest
    obtain ⟨sm, hsm, hp⟩ := Option.bind_eq_some_iff.mp hrest
    have heq : (⟨k, transfer, oc, link, sm⟩ : BindingTailPoints G1 Tom limbs reps) = points :=
      Option.some.inj hp
    rw [← heq]
    exact ⟨not_ne_iff.mp hwidth, hk, htr, hoc, hlink, hsm⟩

/-- Canonical codec using the checked readers for both the signing preimage and
    the five fields retained from the wire proof. -/
def bindingCodec {G1 Tom : Type} {limbs reps coreCount schemaWidth : Nat}
    (request : RegisteredRequest limbs coreCount schemaWidth) (nonce : ByteArray)
    (decodeG1 : ByteArray → Option G1)
    (decodeTom : ByteArray → Option Tom) : DeviceCanonicalCodecs G1 Tom limbs reps coreCount :=
  codec request nonce decodeG1 decodeTom (readBindingTail readP256Compressed decodeG1 decodeTom)

theorem bindingCodec_first_readback {G1 Tom : Type} {limbs reps coreCount schemaWidth : Nat}
    (request : RegisteredRequest limbs coreCount schemaWidth) (nonce : ByteArray)
    (decodeG1 : ByteArray → Option G1)
    (decodeTom : ByteArray → Option Tom)
    (s : (bindingCodec (reps := reps) request nonce decodeG1 decodeTom).Stmt)
    (first : (bindingCodec (reps := reps) request nonce decodeG1 decodeTom).First) :
    ∃ points, readBindingTailPoints readP256Compressed decodeG1 decodeTom first.val = some points ∧
      (bindingCodec request nonce decodeG1 decodeTom).nativeFirst s first =
        points.announcements.withTom
          (DeviceCanonicalCodecs.Stmt.decoded (bindingCodec request nonce decodeG1 decodeTom) s).tom := by
  let c := bindingCodec (reps := reps) request nonce decodeG1 decodeTom
  have h := c.first_decodes first
  change (readBindingTailPoints readP256Compressed decodeG1 decodeTom first.val).map BindingTailPoints.announcements =
    some (DeviceCanonicalCodecs.First.decoded c first) at h
  obtain ⟨points, hread, hfirst⟩ := Option.map_eq_some_iff.mp h
  refine ⟨points, hread, ?_⟩
  change (DeviceCanonicalCodecs.First.decoded c first).withTom _ = _
  rw [← hfirst]

/-- Admit the retained raw tuple by running the same parsers used by the
    canonical socket. The proof fields are generated from the successful reads. -/
def retainLogicalKey {G1 Tom : Type} {limbs reps coreCount : Nat}
    (c : DeviceCanonicalCodecs G1 Tom limbs reps coreCount) (key : LogicalDeviceKey) :
    Option (c.Stmt × c.First) :=
  match hs : c.decodeMessage key.1, hf : c.readTail key.2 with
  | some statement, some first => some (⟨key.1, ⟨statement, hs⟩⟩, ⟨key.2, ⟨first, hf⟩⟩)
  | _, _ => none

/-- The canonical hash address preserves all six producer fields verbatim. -/
theorem retainLogicalKey_exact {G1 Tom : Type} {limbs reps coreCount : Nat}
    (c : DeviceCanonicalCodecs G1 Tom limbs reps coreCount) (key : LogicalDeviceKey)
    {read : c.Stmt × c.First} (h : retainLogicalKey c key = some read) :
    c.hashIn read.1 read.2 = key := by
  unfold retainLogicalKey at h
  split at h <;> cases h
  rfl

end DeviceBinding.AcceptedTranscript
