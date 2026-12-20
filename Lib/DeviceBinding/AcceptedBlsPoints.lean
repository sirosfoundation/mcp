-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BlsBasePrime
import DeviceBinding.AcceptedTranscript
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic

namespace DeviceBinding.AcceptedTranscript

set_option maxRecDepth 1024
set_option exponentiation.threshold 1024

abbrev BlsBase := ZMod blsBasePrime

private theorem bls_neg_one_not_square (x : BlsBase) : x ^ 2 ≠ (-1 : BlsBase) + 0 * x := by
  simp only [zero_mul, add_zero]
  intro hx
  have hnonzero : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hf := ZMod.pow_card_sub_one_eq_one hnonzero
  let n := (blsBasePrime - 3) / 4
  have hexponent : blsBasePrime - 1 = 2 * (2 * n + 1) := by decide
  rw [hexponent, pow_mul, hx, pow_add, pow_mul] at hf
  have heven : (-1 : BlsBase) ^ 2 = 1 := by decide
  have h : (-1 : BlsBase) ≠ 1 := by decide
  exact h (by simpa [heven] using hf)

instance : Fact (∀ x : BlsBase, x ^ 2 ≠ (-1 : BlsBase) + 0 * x) := ⟨bls_neg_one_not_square⟩

abbrev BlsExtension := QuadraticAlgebra BlsBase (-1) 0

private def shortCurve {F : Type} [Field F] (b : F) : WeierstrassCurve.Affine F :=
  ⟨0, 0, 0, 0, b⟩

def blsG1Curve : WeierstrassCurve.Affine BlsBase := shortCurve 4
def blsG2Curve : WeierstrassCurve.Affine BlsExtension := shortCurve ⟨4, 4⟩

private theorem blsG1_nonsingular : blsG1Curve.Δ ≠ 0 := by decide
private theorem blsG2_nonsingular : blsG2Curve.Δ ≠ 0 := by decide

private def shortPointOfEquation {F : Type} [Field F] {b : F} (hΔ : (shortCurve b).Δ ≠ 0)
    (x y : F) (hy : y ^ 2 = x ^ 3 + b) : (shortCurve b).Point :=
  .some x y ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp (by
    apply ((shortCurve b).equation_iff x y).mpr
    simpa [shortCurve] using hy))

/-- The order-r torsion subgroup of the concrete affine curve. -/
def blsTorsion (Point : Type) [AddCommGroup Point] : AddSubgroup Point where
  carrier := {point | blsOrder • point = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; exact (nsmul_add _ _ _).trans (by rw [hx, hy, zero_add])
  neg_mem' := by
    intro x hx
    change blsOrder • x = 0 at hx
    change blsOrder • (-x) = 0
    have hsum : blsOrder • (x + -x) = blsOrder • x + blsOrder • (-x) := nsmul_add _ _ _
    rw [add_neg_cancel, nsmul_zero, hx, zero_add] at hsum
    exact hsum.symm

abbrev BlsG1 := blsTorsion blsG1Curve.Point
abbrev BlsG2 := blsTorsion blsG2Curve.Point

instance : Module BLSScalar BlsG1 :=
  AddCommGroup.zmodModule fun point => Subtype.ext point.property

instance : Module BLSScalar BlsG2 :=
  AddCommGroup.zmodModule fun point => Subtype.ext point.property

private def blsBaseRoot (x : BlsBase) : Option BlsBase :=
  let y : BlsBase := Nat.powMod x.val ((blsBasePrime + 1) / 4) blsBasePrime
  if y ^ 2 = x then some y else none

private def blsExtensionRoot (x : BlsExtension) : Option BlsExtension := do
  if x.im = 0 then
    match blsBaseRoot x.re with
    | some y => some ⟨y, 0⟩
    | none => (blsBaseRoot (-x.re)).map fun y => ⟨0, y⟩
  else
    let normRoot ← blsBaseRoot (x.re ^ 2 + x.im ^ 2)
    let y ← (blsBaseRoot ((x.re + normRoot) / 2)).orElse fun _ =>
      blsBaseRoot ((x.re - normRoot) / 2)
    if y = 0 then none else some ⟨y, x.im / (2 * y)⟩

private def blsGreatestBase (y : BlsBase) : Bool :=
  decide ((blsBasePrime - 1) / 2 < y.val)

private def blsGreatestExtension (y : BlsExtension) : Bool :=
  if y.im = 0 then blsGreatestBase y.re else blsGreatestBase y.im

private inductive BlsCompressed where
  | infinity
  | finite (greatest : Bool) (x : Octets)

private def readBlsCompressed (width : Nat) (input : ByteArray) : Option BlsCompressed := do
  if input.size ≠ width then none else
  match octets input with
  | [] => none
  | first :: rest =>
      let flags := first.toNat / 32
      let coordinate := UInt8.ofNat (first.toNat % 32) :: rest
      if flags = 6 ∧ coordinate = List.replicate width 0 then some .infinity
      else if flags = 4 ∨ flags = 5 then some (.finite (flags == 5) coordinate)
      else none

private def putBlsFlags (greatest : Bool) (x : Octets) : ByteArray :=
  bytes (match x with
    | [] => []
    | first :: rest => UInt8.ofNat (128 + (if greatest then 32 else 0) + first.toNat) :: rest)

/-- The canonical compressed BLS12-381 E1 encoding, including infinity. -/
def encodeBlsG1Point : blsG1Curve.Point → ByteArray
  | .zero => bytes (192 :: List.replicate 47 0)
  | .some x y _ => putBlsFlags (blsGreatestBase y) (frameUint 48 x.val)

/-- The canonical compressed BLS12-381 E2 encoding. The imaginary component
    precedes the real component. -/
def encodeBlsG2Point : blsG2Curve.Point → ByteArray
  | .zero => bytes (192 :: List.replicate 95 0)
  | .some x y _ => putBlsFlags (blsGreatestExtension y)
      (frameUint 48 x.im.val ++ frameUint 48 x.re.val)

private def finishBlsPoint {Point : Type} [AddCommGroup Point] [DecidableEq Point]
    (encode : Point → ByteArray) (allowIdentity : Bool) (input : ByteArray) (point : Point) :
    Option (blsTorsion Point) :=
  if h : blsOrder • point = 0 then
    if (allowIdentity = false ∧ point = 0) ∨ encode point ≠ input then none else
      some ⟨point, h⟩
  else none

private theorem finishBlsPoint_checked {Point : Type} [AddCommGroup Point] [DecidableEq Point]
    {encode : Point → ByteArray} {allowIdentity : Bool} {input : ByteArray} {point : Point}
    {decoded : blsTorsion Point}
    (h : finishBlsPoint encode allowIdentity input point = some decoded) :
    encode decoded.val = input ∧ (allowIdentity = false → decoded.val ≠ 0) := by
  unfold finishBlsPoint at h
  split at h
  next hs =>
    split at h
    next => cases h
    next hc =>
      cases Option.some.inj h
      obtain ⟨hid, hbytes⟩ := not_or.mp hc
      exact ⟨not_ne_iff.mp hbytes, fun hi hz => hid ⟨hi, hz⟩⟩
  next => cases h

private def readBlsG1CurvePoint (input : ByteArray) : Option blsG1Curve.Point := do
  match ← readBlsCompressed 48 input with
  | .infinity => some 0
  | .finite great word =>
      let xNat := unsigned word
      if xNat ≥ blsBasePrime then none else
      let x : BlsBase := xNat
      let root ← blsBaseRoot (x ^ 3 + 4)
      let y := if blsGreatestBase root = great then root else -root
      if hy : y ^ 2 = x ^ 3 + 4 then some (shortPointOfEquation blsG1_nonsingular x y hy) else none

private def readBlsG2CurvePoint (input : ByteArray) : Option blsG2Curve.Point := do
  match ← readBlsCompressed 96 input with
  | .infinity => some 0
  | .finite great word =>
      let im := unsigned (word.take 48)
      let re := unsigned (word.drop 48)
      if re ≥ blsBasePrime ∨ im ≥ blsBasePrime then none else
      let x : BlsExtension := ⟨re, im⟩
      let root ← blsExtensionRoot (x ^ 3 + ⟨4, 4⟩)
      let y := if blsGreatestExtension root = great then root else -root
      if hy : y ^ 2 = x ^ 3 + ⟨4, 4⟩ then
        some (shortPointOfEquation blsG2_nonsingular x y hy)
      else none

/-- The A.6.2.4.7 E1 reader, with the caller's identity policy. -/
def readBlsG1 (allowIdentity : Bool) (input : ByteArray) : Option BlsG1 := do
  let point ← readBlsG1CurvePoint input
  finishBlsPoint encodeBlsG1Point allowIdentity input point

/-- The A.6.2.4.7 issuer key reader excludes the identity in E2. -/
def readBlsIssuerKey (input : ByteArray) : Option BlsG2 := do
  let point ← readBlsG2CurvePoint input
  finishBlsPoint encodeBlsG2Point false input point

theorem readBlsG1_checked {allowIdentity : Bool} {input : ByteArray} {point : BlsG1}
    (h : readBlsG1 allowIdentity input = some point) :
    encodeBlsG1Point point.val = input ∧ (allowIdentity = false → point.val ≠ 0) ∧
      blsOrder • point.val = 0 := by
  obtain ⟨_, _, hfinish⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨(finishBlsPoint_checked hfinish).1, (finishBlsPoint_checked hfinish).2, point.property⟩

/-- An E1 word accepted under the nonidentity policy decodes to the same
    subgroup point in the reader that also permits infinity. -/
theorem readBlsG1_relax_identity {input : ByteArray} {point : BlsG1}
    (h : readBlsG1 false input = some point) : readBlsG1 true input = some point := by
  unfold readBlsG1 at h ⊢
  obtain ⟨p, hPoint, hFinish⟩ := Option.bind_eq_some_iff.mp h
  refine Option.bind_eq_some_iff.mpr ⟨p, hPoint, ?_⟩
  have hEncode : encodeBlsG1Point p = input := by
    unfold finishBlsPoint at hFinish
    split at hFinish
    · split at hFinish
      · cases hFinish
      · rename_i hNotRejected
        exact not_ne_iff.mp (fun hne => hNotRejected (Or.inr hne))
    · cases hFinish
  unfold finishBlsPoint at hFinish ⊢
  split at hFinish
  next hSubgroup =>
    simp [hSubgroup, hEncode] at hFinish ⊢
    exact hFinish.2
  next => cases hFinish

theorem readBlsIssuerKey_checked {input : ByteArray} {point : BlsG2}
    (h : readBlsIssuerKey input = some point) :
    encodeBlsG2Point point.val = input ∧ point.val ≠ 0 ∧ blsOrder • point.val = 0 := by
  obtain ⟨_, _, hfinish⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨(finishBlsPoint_checked hfinish).1, (finishBlsPoint_checked hfinish).2 rfl, point.property⟩

private theorem unsigned_foldl (word : Octets) (initial : Nat) :
    word.foldl (fun value byte => 256 * value + byte.toNat) initial =
      initial * 256 ^ word.length + unsigned word := by
  induction word generalizing initial with
  | nil => simp [unsigned]
  | cons first tail ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, show unsigned (first :: tail) = first.toNat * 256 ^ tail.length + unsigned tail by
      simpa only [unsigned, List.foldl_cons, Nat.mul_zero, Nat.zero_add] using ih first.toNat, pow_succ]
    ring

private theorem unsigned_cons (first : UInt8) (tail : Octets) :
    unsigned (first :: tail) = first.toNat * 256 ^ tail.length + unsigned tail := by
  simpa only [unsigned, List.foldl_cons, Nat.mul_zero, Nat.zero_add] using unsigned_foldl tail first.toNat

private theorem blsCoordinate_fits (x : BlsBase) : x.val < 256 ^ 48 :=
  x.val_lt.trans (by decide)

private theorem blsCoordinate_frame (x : BlsBase) :
    ∃ (first : UInt8) (tail : Octets), frameUint 48 x.val = first :: tail ∧ first.toNat < 32 := by
  have hlen := frameUint_length 48 x.val
  cases h : frameUint 48 x.val with
  | nil => simp [h] at hlen
  | cons first tail =>
    have ht : tail.length = 47 := by
      rw [h, List.length_cons] at hlen
      omega
    have hu := unsigned_frameUint 48 x.val (blsCoordinate_fits x)
    rw [h, unsigned_cons, ht] at hu
    refine ⟨first, tail, rfl, ?_⟩
    by_contra! contra
    have hb := Nat.mul_le_mul_right (256 ^ 47) contra
    have hp : blsBasePrime ≤ 32 * 256 ^ 47 := by decide
    exact (not_le_of_gt x.val_lt) (hp.trans (hb.trans (hu ▸ Nat.le_add_right _ _)))

private theorem flagNumber_lt (greatest : Bool) {octet : UInt8} (h : octet.toNat < 32) :
    128 + (if greatest then 32 else 0) + octet.toNat < 192 := by
  cases greatest <;> simp <;> omega

private theorem readBlsCompressed_putBlsFlags (greatest : Bool) (first : UInt8) (tail : Octets)
    (hFirst : first.toNat < 32) :
    readBlsCompressed (tail.length + 1) (putBlsFlags greatest (first :: tail)) =
      some (.finite greatest (first :: tail)) := by
  let flagged := 128 + (if greatest then 32 else 0) + first.toNat
  have hNat : (UInt8.ofNat flagged).toNat = flagged :=
    UInt8.toNat_ofNat_of_lt' ((flagNumber_lt greatest hFirst).trans (by decide : 192 < UInt8.size))
  have hFlags : flagged / 32 = if greatest then 5 else 4 := by
    cases greatest <;> simp [flagged] <;> omega
  have hCoordinate : UInt8.ofNat (flagged % 32) = first := by
    apply UInt8.toNat_inj.mp
    have hFit : flagged % 32 < UInt8.size := (Nat.mod_lt _ (by decide : 0 < 32)).trans (by decide)
    rw [UInt8.toNat_ofNat_of_lt' hFit]
    cases greatest <;> simp [flagged] <;> omega
  have hSize : (putBlsFlags greatest (first :: tail)).size = tail.length + 1 := by
    simp [putBlsFlags, bytes, ByteArray.size]
  have hOctets : octets (putBlsFlags greatest (first :: tail)) = UInt8.ofNat flagged :: tail := by
    simp [putBlsFlags, bytes, octets, flagged]
  simp only [readBlsCompressed, hSize, ne_eq, not_true_eq_false, ite_false, hOctets, hNat, hFlags,
    hCoordinate]
  cases greatest <;> simp

private theorem putBlsFlags_eq {left right : Bool} {a b : UInt8} {leftTail rightTail : Octets}
    (ha : a.toNat < 32) (hb : b.toNat < 32)
    (h : putBlsFlags left (a :: leftTail) = putBlsFlags right (b :: rightTail)) :
    left = right ∧ a :: leftTail = b :: rightTail := by
  have ho := congrArg octets h
  simp only [putBlsFlags, bytes, octets, List.toList_toArray] at ho
  obtain ⟨hFlag, hTail⟩ := List.cons.inj ho
  have hNumber := congrArg UInt8.toNat hFlag
  rw [UInt8.toNat_ofNat_of_lt' ((flagNumber_lt left ha).trans (by decide : 192 < UInt8.size)),
    UInt8.toNat_ofNat_of_lt' ((flagNumber_lt right hb).trans (by decide : 192 < UInt8.size))] at hNumber
  have hSign : left = right := by
    cases left <;> cases right <;> simp at hNumber ⊢ <;> omega
  subst right
  have hByte : a = b := UInt8.toNat_inj.mp (by omega)
  exact ⟨rfl, hByte ▸ hTail ▸ rfl⟩

private theorem putBlsFlags_ne_infinity {greatest : Bool} {first : UInt8} {tail : Octets} {width : Nat}
    (h : first.toNat < 32) : putBlsFlags greatest (first :: tail) ≠ bytes (192 :: List.replicate width 0) := by
  intro hBytes
  have ho := congrArg octets hBytes
  simp only [putBlsFlags, bytes, octets, List.toList_toArray] at ho
  have hNumber := congrArg UInt8.toNat (List.cons.inj ho).1
  have hf := flagNumber_lt greatest h
  rw [UInt8.toNat_ofNat_of_lt' (hf.trans (by decide : 192 < UInt8.size))] at hNumber
  change _ = 192 at hNumber
  omega

private theorem blsGreatestBase_neg {x : BlsBase} (h : x ≠ 0) :
    blsGreatestBase (-x) ≠ blsGreatestBase x := by
  let _ : NeZero x := ⟨h⟩
  have hv := ZMod.val_neg_of_ne_zero x
  have hlt : x.val < blsBasePrime := x.val_lt
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun hz => h (ZMod.val_injective _ (hz.trans ZMod.val_zero.symm)))
  have hHalf : blsBasePrime = 2 * ((blsBasePrime - 1) / 2) + 1 := by decide
  intro heq
  unfold blsGreatestBase at heq
  rw [hv, decide_eq_decide] at heq
  omega

private theorem blsGreatestExtension_neg {x : BlsExtension} (h : x ≠ 0) :
    blsGreatestExtension (-x) ≠ blsGreatestExtension x := by
  have him : (-x).im = -x.im := rfl
  have hre : (-x).re = -x.re := rfl
  by_cases hx : x.im = 0
  · have hn : x.re ≠ 0 := by
      intro hr
      apply h
      exact QuadraticAlgebra.ext hr hx
    simpa only [blsGreatestExtension, him, hre, hx, neg_zero, ite_true] using blsGreatestBase_neg hn
  · simpa only [blsGreatestExtension, him, neg_eq_zero, ite_eq_right hx] using blsGreatestBase_neg hx

private theorem blsBaseRoot_sq (y : BlsBase) :
    ∃ root, blsBaseRoot (y ^ 2) = some root ∧ root ^ 2 = y ^ 2 := by
  let exponent := (blsBasePrime + 1) / 4
  have hExponent : 2 * exponent * 2 = (blsBasePrime - 1) + 2 := by decide
  have hPow (base : BlsBase) : (Nat.powMod base.val exponent blsBasePrime : BlsBase) = base ^ exponent := by
    rw [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val]
  have hSquare : ((y ^ 2) ^ exponent) ^ 2 = y ^ 2 := by
    simp only [← pow_mul, hExponent, pow_add]
    by_cases h : y = 0
    · simp [h]
    · rw [ZMod.pow_card_sub_one_eq_one h, one_mul]
  refine ⟨(y ^ 2) ^ exponent, ?_, hSquare⟩
  unfold blsBaseRoot
  dsimp only
  have hRoot := hPow (y ^ 2)
  change (Nat.powMod (y ^ 2).val ((blsBasePrime + 1) / 4) blsBasePrime : BlsBase) =
    (y ^ 2) ^ exponent at hRoot
  rw [hRoot, ite_eq_left hSquare]

private theorem readBlsG1CurvePoint_encode (point : blsG1Curve.Point) :
    readBlsG1CurvePoint (encodeBlsG1Point point) = some point := by
  cases point with
  | zero => rfl
  | some x y hPoint =>
    obtain ⟨first, tail, hFrame, hFirst⟩ := blsCoordinate_frame x
    have hWidth : tail.length + 1 = 48 := by
      simpa only [hFrame, List.length_cons] using frameUint_length 48 x.val
    have hRead : readBlsCompressed 48 (putBlsFlags (blsGreatestBase y) (frameUint 48 x.val)) =
        some (.finite (blsGreatestBase y) (frameUint 48 x.val)) := by
      rw [hFrame, ← hWidth]
      exact readBlsCompressed_putBlsFlags (blsGreatestBase y) first tail hFirst
    have hEquation : y ^ 2 = x ^ 3 + 4 := by
      simpa [blsG1Curve, shortCurve] using (blsG1Curve.equation_iff x y).mp hPoint.1
    obtain ⟨root, hRoot, hSquare⟩ := blsBaseRoot_sq y
    have hSign : (if blsGreatestBase root = blsGreatestBase y then root else -root) = y := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSquare with hr | hr
      · simp [hr]
      · by_cases hy : y = 0
        · simp [hr, hy]
        · simp [hr, blsGreatestBase_neg hy]
    have hCast : (x.val : BlsBase) = x := ZMod.natCast_zmod_val x
    simp [readBlsG1CurvePoint, encodeBlsG1Point, hRead, unsigned_frameUint _ _ (blsCoordinate_fits x),
      x.val_lt.not_ge, hCast, ← hEquation, hRoot, hSign, hSquare, shortPointOfEquation]
    rfl

private theorem finishBlsPoint_encode {Point : Type} [AddCommGroup Point] [DecidableEq Point]
    (encode : Point → ByteArray) (allowIdentity : Bool) (point : blsTorsion Point)
    (hIdentity : allowIdentity = false → point.val ≠ 0) :
    finishBlsPoint encode allowIdentity (encode point.val) point.val = some point := by
  have hPolicy : ¬ (allowIdentity = false ∧ point.val = 0) := fun h => hIdentity h.1 h.2
  have hGuard : ¬ ((allowIdentity = false ∧ point.val = 0) ∨
      encode point.val ≠ encode point.val) := by simpa using hPolicy
  have hOrder : blsOrder • point.val = 0 := point.property
  simp only [finishBlsPoint, dite_eq_left hOrder, ite_eq_right hGuard]

/-- Every canonically encoded E1 subgroup point is read back as the same
    element when the caller's identity policy admits it. -/
theorem readBlsG1_encode {allowIdentity : Bool} (point : BlsG1)
    (hIdentity : allowIdentity = false → point.val ≠ 0) :
    readBlsG1 allowIdentity (encodeBlsG1Point point.val) = some point := by
  unfold readBlsG1
  exact Option.bind_eq_some_iff.mpr ⟨point.val, readBlsG1CurvePoint_encode point.val,
    finishBlsPoint_encode encodeBlsG1Point allowIdentity point hIdentity⟩

private theorem blsBaseRoot_checked {value root : BlsBase} (h : blsBaseRoot value = some root) :
    root ^ 2 = value := by
  unfold blsBaseRoot at h
  dsimp only at h
  split at h
  next hSquare =>
    cases h
    exact hSquare
  next => cases h

private theorem blsBaseRoot_neg_sq_none {y : BlsBase} (hNonzero : y ≠ 0) :
    blsBaseRoot (-(y ^ 2)) = none := by
  cases h : blsBaseRoot (-(y ^ 2)) with
  | none => rfl
  | some root =>
    have hSquare := blsBaseRoot_checked h
    have hRatio : (root / y) ^ 2 = -1 := by
      rw [div_pow, hSquare, neg_div, div_self (pow_ne_zero 2 hNonzero)]
    exact (bls_neg_one_not_square (root / y) (by simpa using hRatio)).elim

private theorem blsExtensionRoot_nonreal_value {a b root : BlsBase} (ha : a ≠ 0)
    (hSquare : root ^ 2 = a ^ 2) :
    root ≠ 0 ∧ (⟨root, (2 * a * b) / (2 * root)⟩ : BlsExtension) ^ 2 = (⟨a, b⟩ : BlsExtension) ^ 2 := by
  have hTwo : (2 : BlsBase) ≠ 0 := by decide
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSquare with hr | hr
  · subst root
    have hQuot : (2 * a * b) / (2 * a) = b := (div_eq_iff (mul_ne_zero hTwo ha)).mpr (by ring)
    exact ⟨ha, by rw [hQuot]⟩
  · subst root
    have hNeg : -a ≠ 0 := neg_ne_zero.mpr ha
    have hQuot : (2 * a * b) / (2 * -a) = -b := (div_eq_iff (mul_ne_zero hTwo hNeg)).mpr (by ring)
    refine ⟨hNeg, ?_⟩
    rw [hQuot, show (⟨-a, -b⟩ : BlsExtension) = -(⟨a, b⟩ : BlsExtension) from rfl, neg_sq]

/-- The extension root routine succeeds on every square. The returned root
    can have either sign, which the compressed point reader checks next. -/
private theorem blsExtensionRoot_sq (point : BlsExtension) :
    ∃ root, blsExtensionRoot (point ^ 2) = some root ∧ root ^ 2 = point ^ 2 := by
  obtain ⟨a, b⟩ := point
  have hRe : ((⟨a, b⟩ : BlsExtension) ^ 2).re = a ^ 2 - b ^ 2 := by
    simp only [pow_two, QuadraticAlgebra.re_mul]
    change a * a + (-1) * b * b = a * a - b * b
    ring
  have hIm : ((⟨a, b⟩ : BlsExtension) ^ 2).im = 2 * a * b := by
    simp only [pow_two, QuadraticAlgebra.im_mul]
    change a * b + b * a + 0 * b * b = 2 * a * b
    ring
  by_cases hb : b = 0
  · subst b
    obtain ⟨root, hRoot, hSquare⟩ := blsBaseRoot_sq a
    refine ⟨⟨root, 0⟩, ?_, ?_⟩
    · simp only [blsExtensionRoot, hRe, hIm, mul_zero, zero_pow (by decide : (2 : Nat) ≠ 0),
        sub_zero, ite_true, hRoot]
    · apply QuadraticAlgebra.ext
      · simpa [pow_two] using hSquare
      · simp [pow_two]
  by_cases ha : a = 0
  · subst a
    obtain ⟨root, hRoot, hSquare⟩ := blsBaseRoot_sq b
    refine ⟨⟨0, root⟩, ?_, ?_⟩
    · simp only [blsExtensionRoot, hRe, hIm, mul_zero, zero_mul,
        zero_pow (by decide : (2 : Nat) ≠ 0), zero_sub, neg_neg, ite_true,
        blsBaseRoot_neg_sq_none hb, hRoot, Option.map_some]
    · apply QuadraticAlgebra.ext
      · simpa [pow_two] using congrArg Neg.neg hSquare
      · simp [pow_two]
  have hTwo : (2 : BlsBase) ≠ 0 := by decide
  have hImNe : 2 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero hTwo ha) hb
  have hNormEq : (a ^ 2 - b ^ 2) ^ 2 + (2 * a * b) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 := by ring
  obtain ⟨normRoot, hNorm, hNormSq⟩ := blsBaseRoot_sq (a ^ 2 + b ^ 2)
  obtain ⟨root, hRealRoot, hRealSq⟩ := blsBaseRoot_sq a
  have hChoose :
      (blsBaseRoot ((a ^ 2 - b ^ 2 + normRoot) / 2)).orElse
        (fun _ => blsBaseRoot ((a ^ 2 - b ^ 2 - normRoot) / 2)) = some root := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hNormSq with h | h
    · have hPlus : (a ^ 2 - b ^ 2 + normRoot) / 2 = a ^ 2 :=
        (div_eq_iff hTwo).mpr (by rw [h]; ring)
      simp [hPlus, hRealRoot]
    · have hPlus : (a ^ 2 - b ^ 2 + normRoot) / 2 = -(b ^ 2) :=
        (div_eq_iff hTwo).mpr (by rw [h]; ring)
      have hMinus : (a ^ 2 - b ^ 2 - normRoot) / 2 = a ^ 2 :=
        (div_eq_iff hTwo).mpr (by rw [h]; ring)
      simp [hPlus, hMinus, blsBaseRoot_neg_sq_none hb, hRealRoot]
  obtain ⟨hRootNe, hResult⟩ := blsExtensionRoot_nonreal_value (b := b) ha hRealSq
  refine ⟨⟨root, (2 * a * b) / (2 * root)⟩, ?_, hResult⟩
  simp only [blsExtensionRoot, hRe, hIm, hImNe, ite_false, hNormEq]
  exact Option.bind_eq_some_iff.mpr ⟨normRoot, hNorm,
    Option.bind_eq_some_iff.mpr ⟨root, hChoose, ite_eq_right hRootNe⟩⟩

private theorem readBlsG2CurvePoint_encode (point : blsG2Curve.Point) :
    readBlsG2CurvePoint (encodeBlsG2Point point) = some point := by
  cases point with
  | zero => rfl
  | some x y hPoint =>
    obtain ⟨first, tail, hFrame, hFirst⟩ := blsCoordinate_frame x.im
    have hImWidth : tail.length + 1 = 48 := by
      simpa only [hFrame, List.length_cons] using frameUint_length 48 x.im.val
    have hWidth : (tail ++ frameUint 48 x.re.val).length + 1 = 96 := by
      simp only [List.length_append, frameUint_length]
      omega
    let word := frameUint 48 x.im.val ++ frameUint 48 x.re.val
    have hRead : readBlsCompressed 96 (putBlsFlags (blsGreatestExtension y) word) =
        some (.finite (blsGreatestExtension y) word) := by
      unfold word
      rw [hFrame, List.cons_append, ← hWidth]
      exact readBlsCompressed_putBlsFlags (blsGreatestExtension y) first _ hFirst
    have hTake : word.take 48 = frameUint 48 x.im.val := by
      exact List.take_left' (frameUint_length 48 x.im.val)
    have hDrop : word.drop 48 = frameUint 48 x.re.val := by
      exact List.drop_left' (frameUint_length 48 x.im.val)
    have hEquation : y ^ 2 = x ^ 3 + ⟨4, 4⟩ := by
      simpa [blsG2Curve, shortCurve] using (blsG2Curve.equation_iff x y).mp hPoint.1
    obtain ⟨root, hRoot, hSquare⟩ := blsExtensionRoot_sq y
    have hSign : (if blsGreatestExtension root = blsGreatestExtension y then root else -root) = y := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSquare with hr | hr
      · simp [hr]
      · by_cases hy : y = 0
        · simp [hr, hy]
        · simp [hr, blsGreatestExtension_neg hy]
    change readBlsG2CurvePoint (putBlsFlags (blsGreatestExtension y) word) = some _
    simp [readBlsG2CurvePoint, hRead, hTake, hDrop, unsigned_frameUint _ _ (blsCoordinate_fits x.re),
      unsigned_frameUint _ _ (blsCoordinate_fits x.im), x.re.val_lt.not_ge, x.im.val_lt.not_ge,
      ← hEquation, hRoot, hSign, hSquare, shortPointOfEquation]
    rfl

/-- Every canonically encoded nonidentity E2 subgroup point is read back as
    the same issuer key by the Annex reader. -/
theorem readBlsIssuerKey_encode (point : BlsG2) (hNonidentity : point.val ≠ 0) :
    readBlsIssuerKey (encodeBlsG2Point point.val) = some point := by
  unfold readBlsIssuerKey
  exact Option.bind_eq_some_iff.mpr ⟨point.val, readBlsG2CurvePoint_encode point.val,
    finishBlsPoint_encode encodeBlsG2Point false point (fun _ => hNonidentity)⟩

private theorem blsG2Payload_eq {x y : BlsExtension}
    (h : frameUint 48 x.im.val ++ frameUint 48 x.re.val =
      frameUint 48 y.im.val ++ frameUint 48 y.re.val) : x = y := by
  obtain ⟨hi, hr⟩ := List.append_inj h ((frameUint_length 48 x.im.val).trans (frameUint_length 48 y.im.val).symm)
  have hRe := congrArg unsigned hr
  have hIm := congrArg unsigned hi
  rw [unsigned_frameUint _ _ (blsCoordinate_fits x.re), unsigned_frameUint _ _ (blsCoordinate_fits y.re)] at hRe
  rw [unsigned_frameUint _ _ (blsCoordinate_fits x.im), unsigned_frameUint _ _ (blsCoordinate_fits y.im)] at hIm
  exact QuadraticAlgebra.ext (ZMod.val_injective _ hRe) (ZMod.val_injective _ hIm)

/-- Canonical compressed bytes identify the actual E1 curve point. -/
theorem encodeBlsG1Point_injective : Function.Injective encodeBlsG1Point := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hQ =>
      obtain ⟨first, rest, hx, hFirst⟩ := blsCoordinate_frame x
      simp only [encodeBlsG1Point, hx] at h
      exact (putBlsFlags_ne_infinity hFirst h.symm).elim
  | some x₁ y₁ h₁ =>
    obtain ⟨a, leftTail, hx₁, ha⟩ := blsCoordinate_frame x₁
    cases Q with
    | zero =>
      simp only [encodeBlsG1Point, hx₁] at h
      exact (putBlsFlags_ne_infinity ha h).elim
    | some x₂ y₂ h₂ =>
      obtain ⟨b, rightTail, hx₂, hb⟩ := blsCoordinate_frame x₂
      simp only [encodeBlsG1Point, hx₁, hx₂] at h
      obtain ⟨hSign, hPayload⟩ := putBlsFlags_eq ha hb h
      have hxWords := hx₁.trans (hPayload.trans hx₂.symm)
      have hxValues := congrArg unsigned hxWords
      rw [unsigned_frameUint _ _ (blsCoordinate_fits x₁),
        unsigned_frameUint _ _ (blsCoordinate_fits x₂)] at hxValues
      have hx : x₁ = x₂ := ZMod.val_injective _ hxValues
      have hy : y₁ = y₂ := by
        rcases blsG1Curve.Y_eq_of_X_eq h₁.1 h₂.1 hx with hy | hy
        · exact hy
        · simp only [WeierstrassCurve.Affine.negY, blsG1Curve, shortCurve, zero_mul, sub_zero] at hy
          by_cases hZero : y₂ = 0
          · simpa [hZero] using hy
          · rw [hy] at hSign
            exact (blsGreatestBase_neg hZero hSign).elim
      subst x₂
      subst y₂
      rfl

/-- The canonical point word is 48 octets, including infinity. -/
theorem encodeBlsG1Point_length (point : blsG1Curve.Point) : (octets (encodeBlsG1Point point)).length = 48 := by
  cases point with
  | zero => rfl
  | some x y h =>
    obtain ⟨head, tail, hFrame, _⟩ := blsCoordinate_frame x
    simpa [encodeBlsG1Point, putBlsFlags, bytes, octets, hFrame] using
      frameUint_length 48 x.val

/-- Canonical compressed bytes identify the actual E2 curve point. -/
theorem encodeBlsG2Point_injective : Function.Injective encodeBlsG2Point := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hQ =>
      obtain ⟨first, rest, hx, hFirst⟩ := blsCoordinate_frame x.im
      simp only [encodeBlsG2Point, hx, List.cons_append] at h
      exact (putBlsFlags_ne_infinity hFirst h.symm).elim
  | some x₁ y₁ h₁ =>
    obtain ⟨a, leftTail, hx₁, ha⟩ := blsCoordinate_frame x₁.im
    cases Q with
    | zero =>
      simp only [encodeBlsG2Point, hx₁, List.cons_append] at h
      exact (putBlsFlags_ne_infinity ha h).elim
    | some x₂ y₂ h₂ =>
      obtain ⟨b, rightTail, hx₂, hb⟩ := blsCoordinate_frame x₂.im
      simp only [encodeBlsG2Point, hx₁, hx₂, List.cons_append] at h
      obtain ⟨hSign, hPayload⟩ := putBlsFlags_eq ha hb h
      have hx : x₁ = x₂ := blsG2Payload_eq (by simpa only [hx₁, hx₂, List.cons_append] using hPayload)
      have hy : y₁ = y₂ := by
        rcases blsG2Curve.Y_eq_of_X_eq h₁.1 h₂.1 hx with hy | hy
        · exact hy
        · simp only [WeierstrassCurve.Affine.negY, blsG2Curve, shortCurve, zero_mul, sub_zero] at hy
          by_cases hZero : y₂ = 0
          · simpa [hZero] using hy
          · rw [hy] at hSign
            exact (blsGreatestExtension_neg hZero hSign).elim
      subst x₂
      subst y₂
      rfl

/-- If the issuer decoder accepts a point's canonical encoding, it returns
    that exact subgroup element. -/
theorem readBlsIssuerKey_eq_of_encode {expected point : BlsG2}
    (h : readBlsIssuerKey (encodeBlsG2Point expected.val) = some point) : point = expected :=
  Subtype.ext (encodeBlsG2Point_injective (readBlsIssuerKey_checked h).1)

end DeviceBinding.AcceptedTranscript
