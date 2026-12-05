-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.KestrelShortAffine
import DeviceBinding.FixedEphSource

namespace DeviceBinding.AcceptedTranscript.TomSource

open DeviceBinding.KestrelShortAffine

private theorem words (p : TomPoint) :
    coordinates (tomBInteger : TomCoordinate) p = tomCanonicalCoordinates p := by
  cases p <;> rfl

theorem words_injective : Function.Injective tomCanonicalCoordinates := by
  intro a c h
  cases a with
  | zero => cases c <;> first | rfl | contradiction
  | some x y ha =>
    cases c with
    | zero => contradiction
    | some u v hc =>
      change some (x.val, y.val) = some (u.val, v.val) at h
      have hp := Option.some.inj h
      obtain rfl := ZMod.val_injective tomBasePrime (congrArg Prod.fst hp)
      obtain rfl := ZMod.val_injective tomBasePrime (congrArg Prod.snd hp)
      rfl

abbrev Point := Set.range tomCanonicalCoordinates

noncomputable def canonical : TomPoint ≃ Point := Equiv.ofInjective _ words_injective

theorem canonical_val (p : TomPoint) : (canonical p).val = tomCanonicalCoordinates p := rfl

private theorem decode_val (w : Point) : tomCanonicalCoordinates (canonical.symm w) = w.val :=
  (canonical_val _).symm.trans (congrArg Subtype.val (canonical.apply_symm_apply w))

private theorem tom_add (p q : TomPoint) :
    add tomBasePrime (tomCanonicalCoordinates p) (tomCanonicalCoordinates q) =
      tomCanonicalCoordinates (p + q) := by
  rw [← words p, ← words q, ← words (p + q)]
  exact add_correct (tomBInteger : TomCoordinate) (by decide) p q

private theorem tom_neg (p : TomPoint) :
    negate tomBasePrime (tomCanonicalCoordinates p) = tomCanonicalCoordinates (-p) := by
  rw [← words p, ← words (-p)]
  exact negate_correct (tomBInteger : TomCoordinate) p

private theorem tom_scale (p : TomPoint) (n : Nat) :
    naturalScale tomBasePrime (tomCanonicalCoordinates p) (n % tomOrder) =
      tomCanonicalCoordinates ((n : TomScalar) • p) := by
  rw [tom_smul_eq_nsmul, ZMod.val_natCast]
  rw [← words p, ← words ((n % tomOrder) • p)]
  exact scale_correct (tomBInteger : TomCoordinate) (by decide) p (n % tomOrder)

noncomputable def plus (a b : Point) : Point :=
  ⟨add tomBasePrime a.val b.val, canonical.symm a + canonical.symm b, by
    rw [← decode_val a, ← decode_val b, tom_add]⟩

noncomputable def minus (a b : Point) : Point :=
  ⟨add tomBasePrime a.val (negate tomBasePrime b.val), canonical.symm a - canonical.symm b, by
    rw [← decode_val a, ← decode_val b, tom_neg, tom_add, sub_eq_add_neg]⟩

noncomputable def times (a : Point) (n : Nat) : Point :=
  ⟨naturalScale tomBasePrime a.val (n % tomOrder), (n : TomScalar) • canonical.symm a, by
    rw [← decode_val a, tom_scale]⟩

/-- Kestrel's Tom verifier operations with distinct coordinate and scalar moduli. -/
noncomputable def interpretation : TomLinkInterpretation Point where
  identity := canonical 0
  gt := canonical tomGT
  ht := canonical tomHT
  point := canonical.symm
  add := plus
  sub := minus
  scale := times
  pointIdentity a := by
    constructor
    · intro h
      exact (canonical.apply_symm_apply a).symm.trans (congrArg canonical h)
    · rintro rfl
      exact canonical.symm_apply_apply _
  pointAdd a b := by
    apply words_injective
    rw [decode_val]
    change add tomBasePrime a.val b.val = _
    rw [← decode_val a, ← decode_val b, tom_add]
  pointSub a b := by
    apply words_injective
    rw [decode_val]
    change add tomBasePrime a.val (negate tomBasePrime b.val) = _
    rw [← decode_val a, ← decode_val b, tom_neg, tom_add, sub_eq_add_neg]
  pointScale a n := by
    apply words_injective
    rw [decode_val]
    change naturalScale tomBasePrime a.val (n % tomOrder) = _
    rw [← decode_val a, tom_scale]
  pointGT := canonical.symm_apply_apply _
  pointHT := canonical.symm_apply_apply _

def encode (a : Point) : ByteArray :=
  bytes (match a.val with
    | none => List.replicate 33 0
    | some (x, y) => UInt8.ofNat (2 + y % 2) :: frameUint 32 x)

theorem encode_correct (a : Point) : encode a = encodeTomCompressed (interpretation.point a) := by
  change _ = encodeTomCompressed (canonical.symm a)
  unfold encodeTomCompressed encode
  rw [decode_val]
  cases a.val <;> rfl

/-- Supply Tom arithmetic and canonical encoding to the source EPH transport. -/
noncomputable def eph {Bls : Type} (bls : BlsTransferInterpretation Bls)
    (enc : Bls → ByteArray) (codec : ∀ p, enc p = encodeBlsG1Point (bls.point p).val) :
    EphSourcePrimitiveInterpretation Bls Point :=
  ⟨bls, interpretation, enc, encode, codec, encode_correct⟩

end DeviceBinding.AcceptedTranscript.TomSource
