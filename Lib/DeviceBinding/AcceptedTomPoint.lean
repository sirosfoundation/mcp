-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedBindingTail
import DeviceBinding.P256Order
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

namespace DeviceBinding.AcceptedTranscript

set_option maxRecDepth 1024
set_option exponentiation.threshold 1024

/-- The base-field modulus of Tom-256 in Annex A.7.2.2. The P-256 base-field
    modulus is instead the Tom-256 scalar-field modulus. -/
def tomBasePrime : Nat := 0xffffffff0000000100000000000000017e72b42b30e7317793135661b1c4b117

open Mathlib.Tactic.Primality (prime_of_lucasCheck)

private theorem prime_130451333 : Nat.Prime 130451333 := by
  refine prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (11, 1), (383, 1), (7741, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, List.forall_mem_nil _⟩

private theorem prime_131871911 : Nat.Prime 131871911 := by
  refine prime_of_lucasCheck (a := 13)
    (factorization := [(2, 1), (5, 1), (13187191, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, List.forall_mem_nil _⟩

private theorem prime_372429121 : Nat.Prime 372429121 := by
  refine prime_of_lucasCheck (a := 17)
    (factorization := [(2, 6), (3, 1), (5, 1), (7, 1), (157, 1), (353, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    List.forall_mem_nil _⟩

private theorem prime_25038316241 : Nat.Prime 25038316241 := by
  refine prime_of_lucasCheck (a := 6)
    (factorization := [(2, 4), (5, 1), (7, 1), (41, 1), (1090519, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, List.forall_mem_nil
    _⟩

private theorem prime_21358565388343 : Nat.Prime 21358565388343 := by
  refine prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (3, 3), (7, 2), (13, 2), (23, 1), (239, 1), (8689, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
    norm_num, List.forall_mem_nil _⟩

private theorem prime_4074203843654499689 : Nat.Prime 4074203843654499689 := by
  refine prime_of_lucasCheck (a := 3)
    (factorization := [(2, 3), (7, 1), (9461, 1), (58313, 1), (131871911, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_131871911,
    List.forall_mem_nil _⟩

private theorem prime_43415795160623359227661593356020577659979166725431 : Nat.Prime 43415795160623359227661593356020577659979166725431 := by
  refine prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 1), (5, 1), (13, 1), (557, 1), (15018673, 1), (130451333, 1),
      (25038316241, 1), (4074203843654499689, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    prime_130451333, prime_25038316241, prime_4074203843654499689, List.forall_mem_nil _⟩

theorem tomBasePrime_prime : tomBasePrime.Prime := by
  refine prime_of_lucasCheck (a := 6)
    (factorization := [(2, 1), (3, 3), (7, 1), (887, 1), (372429121, 1), (21358565388343, 1),
      (43415795160623359227661593356020577659979166725431, 1)])
    ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_372429121,
    prime_21358565388343, prime_43415795160623359227661593356020577659979166725431,
    List.forall_mem_nil _⟩

instance : Fact tomBasePrime.Prime := ⟨tomBasePrime_prime⟩

abbrev TomCoordinate := ZMod tomBasePrime

/-- The A.7.2.2 integer coefficient for Tom-256. -/
def tomBInteger : Nat :=
  81531206846337786915455327229510804132577517753388365729879493166393691077718

private def tomB : TomCoordinate := (tomBInteger : TomCoordinate)

def tomCurve : WeierstrassCurve.Affine TomCoordinate := ⟨0, 0, 0, -3, tomB⟩

abbrev TomPoint := tomCurve.Point

/-- Canonical affine coordinates, with `none` at infinity. -/
def tomCanonicalCoordinates : TomPoint → Option (Nat × Nat)
  | .zero => none
  | .some x y _ => some (x.val, y.val)

/-- Compress a Tom-256 point to its A.7.2.3 canonical 33-octet word. -/
def encodeTomCompressed (point : TomPoint) : ByteArray :=
  bytes (match tomCanonicalCoordinates point with
  | none => List.replicate 33 0
  | some (x, y) => UInt8.ofNat (2 + y % 2) :: frameUint 32 x)

private theorem tom_discriminant_ne_zero : tomCurve.Δ ≠ 0 := by decide

private def tomPointOfEquation (x y : TomCoordinate)
    (h : y ^ 2 = x ^ 3 - 3 * x + tomB) : TomPoint :=
  .some x y ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    tom_discriminant_ne_zero).mp (by
      apply (tomCurve.equation_iff x y).mpr
      change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + (-3) * x + tomB
      simpa only [zero_mul, add_zero, neg_mul, sub_eq_add_neg] using h))

/-- The first Tom-256 Pedersen generator used by the Annex verifier. -/
def tomGT : TomPoint :=
  tomPointOfEquation 3 40902200210088653215032584946694356296222563095503428277299570638400093548589
    (by decide)

/-- The second Tom-256 Pedersen generator used by the Annex verifier. -/
def tomHT : TomPoint :=
  tomPointOfEquation 5 28281484859698624956664858566852274012236038028101624500031073655422126514829
    (by decide)

private def tomCubicInverse : ShortCurveCubic.Coeff tomBasePrime :=
  (0x22dedb4fa2c1e923d884970c59bf20a1948b14ff1f442d95cd60e5fb0f589769,
   0x87845c0414e8eff9b35ca5f691484f31dea3520ecd9f47d31df8a77d077058a4,
   0x639de50f41f533f6edc38ae06a179921302cb541cffdc60c74e1e28f0fa1ae72)

set_option maxHeartbeats 1500000 in
private theorem tomCubic_no_root (x : TomCoordinate) : x ^ 3 - 3 * x + tomB ≠ 0 :=
  ShortCurveCubic.no_root_of_certificate
    (show ShortCurveCubic.IsCertificate tomB (ShortCurveCubic.bits256 tomBasePrime) tomCubicInverse from
      ⟨by decide +kernel, by decide +kernel⟩) x

private def tomGTHigh : TomPoint :=
  tomPointOfEquation
    0x5c531ff7bca2c8ce08c9d700116312b90bc2c993ac9dea5e5b349e3638b3bc50
    0xb7f2f552ae0e6daa9f9ff166f620847a829fb43f16fbbc2bf1de63553edffb23 (by decide)

private def tomGTLow : TomPoint :=
  tomPointOfEquation
    0x6bbde546c18d54918986f7d4c5593870b161212f2467522e3aed9c9cd65095a9
    0x65463015daaf44a182b7ce84557d7f474c7c549bd9cc085611ac9b699e076e0 (by decide)

set_option maxHeartbeats 450000 in
private theorem tomGT_nsmul_order : tomOrder • tomGT = 0 := by
  -- Splitting the scalar limits the size of each kernel reduction.
  let high : Nat := 0xffffffff000000010000000000000000
  let low : Nat := 0xffffffffffffffffffffffff
  let radix : Nat := 2 ^ 128
  have hHigh : high • tomGT = tomGTHigh := by decide +kernel
  have hLow : low • tomGT = tomGTLow := by decide +kernel
  have hSum : radix • tomGTHigh + tomGTLow = 0 := by decide +kernel
  rw [show tomOrder = high * radix + low by decide, add_nsmul, mul_nsmul, hHigh, hLow]
  exact hSum

/-- The registered first Tom-256 generator has the full prime order. -/
theorem tomGT_order : addOrderOf tomGT = tomOrder :=
  addOrderOf_eq_prime tomGT_nsmul_order (WeierstrassCurve.Affine.Point.some_ne_zero _)

/-- The registered Tom-256 scalar modulus annihilates the entire concrete curve. -/
theorem tom_order_annihilates (Q : TomPoint) : tomOrder • Q = 0 :=
  ShortCurveOrder.order_annihilates tomGT_order (by decide) (by decide) tomCubic_no_root Q

/-- The second registered Tom-256 generator also has the full prime order. -/
theorem tomHT_order : addOrderOf tomHT = tomOrder :=
  addOrderOf_eq_prime (tom_order_annihilates tomHT) (WeierstrassCurve.Affine.Point.some_ne_zero _)

instance : Module TomScalar TomPoint := AddCommGroup.zmodModule tom_order_annihilates

/-- The concrete scalar action is repeated addition by the canonical representative. -/
theorem tom_smul_eq_nsmul (scalar : TomScalar) (point : TomPoint) : scalar • point = scalar.val • point := by
  rw [← Nat.cast_smul_eq_nsmul TomScalar, ZMod.natCast_zmod_val]

private def tomParityRoot (tag : UInt8) (root : Nat) : Nat :=
  if root % 2 = tag.toNat - 2 then root else tomBasePrime - root

/-- The A.7.2.3 Tom-256 decoder. The all-zero word is its identity encoding.
    Finite points use the original x-coordinate and the y parity in the tag. -/
def readTomCompressed (input : ByteArray) : Option TomPoint :=
  let word := octets input
  if word = List.replicate 33 0 then some 0 else
  match word with
  | [] => none
  | tag :: xOctets =>
      if xOctets.length ≠ 32 ∨ (tag ≠ 2 ∧ tag ≠ 3) then none else
      let xNat := unsigned xOctets
      if xNat ≥ tomBasePrime then none else
      let x : TomCoordinate := xNat
      let rhs := x ^ 3 - 3 * x + tomB
      let root := Nat.powMod rhs.val ((tomBasePrime + 1) / 4) tomBasePrime
      if root * root % tomBasePrime ≠ rhs.val then none else
      let yNat := tomParityRoot tag root
      if yNat ≥ tomBasePrime ∨ yNat % 2 ≠ tag.toNat - 2 then none else
      let y : TomCoordinate := yNat
      if h : y ^ 2 = rhs then some (tomPointOfEquation x y h) else none

/-- The Tom point reader retains the octet word's coordinate, identifies the
    unique identity encoding, and checks the compressed tag against y. -/
theorem readTomCompressed_sound {input : ByteArray} {point : TomPoint}
    (h : readTomCompressed input = some point) :
    (point = 0 ∧ octets input = List.replicate 33 0) ∨
    ∃ (tag : UInt8) (xOctets : Octets) (y : Nat), octets input = tag :: xOctets ∧
      xOctets.length = 32 ∧ (tag = 2 ∨ tag = 3) ∧
      unsigned xOctets < tomBasePrime ∧ y < tomBasePrime ∧ y % 2 = tag.toNat - 2 ∧
      tomCanonicalCoordinates point = some (unsigned xOctets, y) := by
  unfold readTomCompressed at h
  dsimp only at h
  split at h
  next hi => exact Or.inl ⟨(Option.some.inj h).symm, hi⟩
  next hi =>
    cases hs : octets input with
    | nil => simp [hs] at h
    | cons tag xs =>
      simp only [hs] at h
      split at h
      next => cases h
      next hlen =>
        split at h
        next => cases h
        next hx =>
          split at h
          next => cases h
          next hroot =>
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
                refine Or.inr ⟨tag, xs, _, rfl, not_ne_iff.mp hl, htags, Nat.lt_of_not_ge hx,
                  Nat.lt_of_not_ge hy, not_ne_iff.mp hparity, ?_⟩
                rw [← Option.some.inj h]
                simp only [tomPointOfEquation, tomCanonicalCoordinates,
                  ZMod.val_natCast_of_lt (Nat.lt_of_not_ge hx), ZMod.val_natCast_of_lt (Nat.lt_of_not_ge hy)]
              next => cases h

theorem readTomCompressed_canonical {input : ByteArray} {point : TomPoint}
    (h : readTomCompressed input = some point) : encodeTomCompressed point = input := by
  have hbytes : bytes (octets input) = input := by cases input; simp [bytes, octets]
  rcases readTomCompressed_sound h with ⟨rfl, hidentity⟩ | ⟨tag, word, y, hinput, hlen, htag, _, _, hparity, hcoord⟩
  · exact (congrArg bytes hidentity).symm.trans hbytes
  · have hword : frameUint 32 (unsigned word) = word := by
      rw [← hlen, frameUint_unsigned]
    have htag' : UInt8.ofNat (2 + y % 2) = tag := by
      rcases htag with rfl | rfl <;> rw [hparity] <;> decide
    rw [encodeTomCompressed, hcoord]
    change bytes (UInt8.ofNat (2 + y % 2) :: frameUint 32 (unsigned word)) = input
    rw [htag', hword]
    exact (congrArg bytes hinput).symm.trans hbytes

/-- The Tom-256 reader returns the original point on its canonical word.
    The all-zero word is admitted for the identity. -/
theorem readTomCompressed_encode (point : TomPoint) :
    readTomCompressed (encodeTomCompressed point) = some point := by
  cases point with
  | zero => rfl
  | some x y hPoint =>
    let tag := UInt8.ofNat (2 + y.val % 2)
    have hWord : octets (encodeTomCompressed (.some x y hPoint)) = tag :: frameUint 32 x.val := by
      simp [encodeTomCompressed, tomCanonicalCoordinates, tag, bytes, octets]
    have hNotIdentity : tag :: frameUint 32 x.val ≠ List.replicate 33 0 := by
      intro h
      change tag :: frameUint 32 x.val = 0 :: List.replicate 32 0 at h
      exact sec1Tag_ne_zero y.val (List.cons.inj h).1
    have hTag : ¬ (tag ≠ 2 ∧ tag ≠ 3) := by
      rcases sec1Tag_valid y.val with hTwo | hThree
      · exact fun hz => hz.1 hTwo
      · exact fun hz => hz.2 hThree
    have hParity : tag.toNat - 2 = y.val % 2 := by
      rw [sec1Tag_toNat]
      omega
    have hFit : x.val < 256 ^ 32 := x.val_lt.trans (by decide : tomBasePrime < 256 ^ 32)
    have hEquation : y ^ 2 = x ^ 3 - 3 * x + tomB := by
      have he := (tomCurve.equation_iff x y).mp hPoint.1
      change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + (-3) * x + tomB at he
      simpa only [zero_mul, add_zero, neg_mul, sub_eq_add_neg] using he
    obtain ⟨hSquare, hRoot⟩ := sec1RootOfSquare (by decide : tomBasePrime % 4 = 3) y
    unfold readTomCompressed
    rw [hWord]
    simp only [hNotIdentity, ite_false, frameUint_length, ne_self_iff_false, false_or, hTag,
      unsigned_frameUint _ _ hFit, x.val_lt.not_ge, ZMod.natCast_zmod_val, ← hEquation,
      hSquare, tomParityRoot, hParity, hRoot, y.val_lt.not_ge, dite_true]
    rfl

/-- The Tom-256 reader accepts the original canonical word of admitted
    finite integer coordinates satisfying the Tom-256 residue equation. -/
theorem readTomCompressed_of_residue {x y : Nat} (hx : x < tomBasePrime) (hy : y < tomBasePrime)
    (h : ((y : Int) ^ 2) % (tomBasePrime : Int) =
      ((x : Int) ^ 3 - 3 * x + (tomBInteger : Int)) %
        (tomBasePrime : Int)) :
    ∃ point, readTomCompressed (frameSec1Finite x y) = some point ∧
      tomCanonicalCoordinates point = some (x, y) := by
  have he : (y : TomCoordinate) ^ 2 = (x : TomCoordinate) ^ 3 - 3 * x + tomB :=
    sec1Equation_of_residue h
  let point := tomPointOfEquation (x : TomCoordinate) (y : TomCoordinate) he
  have hc : tomCanonicalCoordinates point = some (x, y) := by
    simp only [point, tomPointOfEquation, tomCanonicalCoordinates,
      ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]
  have hEnc : encodeTomCompressed point = frameSec1Finite x y := by
    simp only [encodeTomCompressed, hc, frameSec1Finite]
  exact ⟨point, hEnc ▸ readTomCompressed_encode point, hc⟩

end DeviceBinding.AcceptedTranscript
