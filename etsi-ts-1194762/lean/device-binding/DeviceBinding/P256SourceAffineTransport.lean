-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.P256SourceScaleTransport

namespace DeviceBinding.AcceptedTranscript

set_option maxHeartbeats 1500000

private def affineAddWord (x y : Nat) : Nat := (x + y) % tomOrder
private def affineMulWord (x y : Nat) : Nat := (x * y) % tomOrder
private def affineSubWord (x y : Nat) : Nat := (((x : Int) - y) % (tomOrder : Int)).toNat
private def affineDivWord (x y : Nat) : Nat := affineMulWord x (Nat.powMod y (tomOrder - 2) tomOrder)

private theorem affineAddWord_val (x y : TomScalar) : affineAddWord x.val y.val = (x + y).val :=
  (ZMod.val_add x y).symm

private theorem affineMulWord_val (x y : TomScalar) : affineMulWord x.val y.val = (x * y).val :=
  (ZMod.val_mul x y).symm

private theorem affineSubWord_val (x y : TomScalar) : affineSubWord x.val y.val = (x - y).val := by
  have h := ZMod.val_intCast (n := tomOrder) ((x.val : Int) - y.val)
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
  exact (congrArg Int.toNat h).symm

private theorem primeInverseWord_val {p : Nat} [Fact p.Prime] (large : 2 < p) (y : ZMod p) :
    Nat.powMod y.val (p - 2) p = (y⁻¹).val := by
  have hPow : ((Nat.powMod y.val (p - 2) p : Nat) : ZMod p) = y ^ (p - 2) := by
    rw [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val]
  have hEq : y ^ (p - 2) = y⁻¹ := by
    by_cases hz : y = 0
    · rw [hz, inv_zero, zero_pow (by omega : p - 2 ≠ 0)]
    · apply mul_left_cancel₀ hz
      rw [mul_inv_cancel₀ hz, ← pow_succ', show p - 2 + 1 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hz
  have h := congrArg ZMod.val (hPow.trans hEq)
  rw [ZMod.val_natCast_of_lt (by
    rw [Nat.powMod_def]
    exact Nat.mod_lt _ (Fact.out : p.Prime).pos)] at h
  exact h

private theorem affineDivWord_val (x y : TomScalar) : affineDivWord x.val y.val = (x / y).val := by
  rw [affineDivWord, primeInverseWord_val (by decide : 2 < tomOrder), affineMulWord_val, div_eq_mul_inv]

/-- The guarded Kestrel `curve-group-+` formulas at the registered P-256
constants. The result uses the `ep-from-ecurve` coordinate convention. -/
def kestrelP256AffineAdd : P256SourceCoordinates → P256SourceCoordinates → P256SourceCoordinates
  | none, p => p
  | p, none => p
  | some (x₁, y₁), some (x₂, y₂) =>
    if x₁ = x₂ then
      if affineAddWord y₁ y₂ = 0 then none else
        let slope := affineDivWord (affineAddWord (affineMulWord 3 (affineMulWord x₁ x₁)) (tomOrder - 3))
          (affineMulWord 2 y₁)
        let x₃ := affineSubWord (affineMulWord slope slope) (affineMulWord 2 x₁)
        some (x₃, affineSubWord (affineMulWord slope (affineSubWord x₁ x₃)) y₁)
    else
      let slope := affineDivWord (affineSubWord y₂ y₁) (affineSubWord x₂ x₁)
      let x₃ := affineSubWord (affineSubWord (affineMulWord slope slope) x₁) x₂
      some (x₃, affineSubWord (affineMulWord slope (affineSubWord x₁ x₃)) y₁)

open WeierstrassCurve.Affine in
private theorem p256NegY_eq (x y : TomScalar) : p256Curve.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, p256Curve]

private theorem three_val : (3 : TomScalar).val = 3 := by decide
private theorem two_val : (2 : TomScalar).val = 2 := by decide
private theorem neg_three_val : (-3 : TomScalar).val = tomOrder - 3 := by
  let _ : NeZero (3 : TomScalar) := ⟨by decide⟩
  rw [ZMod.val_neg_of_ne_zero, three_val]

open WeierstrassCurve.Affine in
private theorem p256AddX_eq (x₁ x₂ slope : TomScalar) :
    p256Curve.addX x₁ x₂ slope = slope * slope - x₁ - x₂ := by
  simp [addX, p256Curve, pow_two]

open WeierstrassCurve.Affine in
private theorem p256AddY_eq (x₁ x₂ y₁ slope : TomScalar) :
    p256Curve.addY x₁ x₂ y₁ slope = slope * (x₁ - p256Curve.addX x₁ x₂ slope) - y₁ := by
  simp only [addY, negY, negAddY, p256Curve]
  ring

/-- Canonical identity, inverse, distinct-x and tangent cases of the source
formulas coincide with the native group on admitted P-256 points. -/
theorem kestrelP256AffineAdd_correct (a b : P256Point) :
    kestrelP256AffineAdd (p256CanonicalCoordinates a) (p256CanonicalCoordinates b) =
      p256CanonicalCoordinates (a + b) := by
  cases a with
  | zero => rw [show (WeierstrassCurve.Affine.Point.zero : P256Point) = 0 from rfl, zero_add]; rfl
  | some x₁ y₁ h₁ =>
    cases b with
    | zero => rw [show (WeierstrassCurve.Affine.Point.zero : P256Point) = 0 from rfl, add_zero]; rfl
    | some x₂ y₂ h₂ =>
      simp only [p256CanonicalCoordinates, kestrelP256AffineAdd]
      by_cases hx : x₁ = x₂
      · subst x₂
        rw [ite_eq_left rfl, affineAddWord_val]
        by_cases hy : y₁ = p256Curve.negY x₁ y₂
        · have hSum : y₁ + y₂ = 0 := by rw [hy, p256NegY_eq, neg_add_cancel]
          rw [hSum, ZMod.val_zero, ite_eq_left rfl, WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy]
        · have hSum : y₁ + y₂ ≠ 0 := by
            intro hz
            apply hy
            rw [p256NegY_eq]
            exact eq_neg_of_add_eq_zero_left hz
          have hVal : (y₁ + y₂).val ≠ 0 := fun h => hSum (ZMod.val_injective tomOrder (h.trans ZMod.val_zero.symm))
          rw [ite_eq_right hVal, WeierstrassCurve.Affine.Point.add_of_Y_ne hy]
          have hSlope : p256Curve.slope x₁ x₁ y₁ y₂ = (3 * (x₁ * x₁) + -3) / (y₁ + y₁) := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, p256NegY_eq]
            simp only [p256Curve, mul_zero, zero_mul, add_zero, sub_zero, pow_two, sub_neg_eq_add]
          rw [← neg_three_val]
          simp only [← three_val, ← two_val, affineMulWord_val, affineAddWord_val, affineDivWord_val, affineSubWord_val,
            p256AddY_eq, p256AddX_eq, two_mul, ← hSlope, sub_sub]
      · rw [ite_eq_right (fun h => hx (ZMod.val_injective tomOrder h)), WeierstrassCurve.Affine.Point.add_of_X_ne hx]
        have hSlope : p256Curve.slope x₁ x₂ y₁ y₂ = (y₂ - y₁) / (x₂ - x₁) := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx, ← neg_sub y₂ y₁, ← neg_sub x₂ x₁, neg_div_neg_eq]
        simp only [affineSubWord_val, affineMulWord_val, affineDivWord_val, ← hSlope,
          p256AddY_eq, p256AddX_eq]

/-- The guarded Kestrel `curve-scalar-*` recursion with canonical coordinates.
The caller reduces the scalar modulo `p256Order` as in `ep-p256-scale`. -/
def kestrelP256NaturalScale (point : P256SourceCoordinates) (scalar : Nat) : P256SourceCoordinates :=
  if scalar = 0 then none else
    if scalar = 1 then point else
      if scalar % 2 = 0 then
        let half := kestrelP256NaturalScale point (scalar / 2)
        kestrelP256AffineAdd half half
      else kestrelP256AffineAdd point (kestrelP256NaturalScale point (scalar - 1))
termination_by scalar
decreasing_by all_goals omega

theorem kestrelP256NaturalScale_recursion : P256SourceScaleRecursion kestrelP256AffineAdd kestrelP256NaturalScale := by
  constructor
  · intro p
    rw [kestrelP256NaturalScale, ite_eq_left rfl]
  · intro p
    rw [kestrelP256NaturalScale, ite_eq_right (by decide : (1 : Nat) ≠ 0), ite_eq_left rfl]
  · intro p m hm
    rw [kestrelP256NaturalScale, ite_eq_right (by omega : 2 * m ≠ 0), ite_eq_right (by omega : 2 * m ≠ 1),
      ite_eq_left (show 2 * m % 2 = 0 by omega), show 2 * m / 2 = m by omega]
  · intro p m hm
    rw [kestrelP256NaturalScale, ite_eq_right (by omega : 2 * m + 1 ≠ 0), ite_eq_right (by omega : 2 * m + 1 ≠ 1),
      ite_eq_right (show (2 * m + 1) % 2 ≠ 0 by omega), Nat.add_sub_cancel]

/-- The canonicalized source implementation, including its initial scalar
reduction, agrees with native scaling on every admitted point. -/
theorem kestrelP256Scale_eq_native (p : P256Point) (scalar : Nat) :
    kestrelP256NaturalScale (p256CanonicalCoordinates p) (scalar % p256Order) =
      p256CanonicalCoordinates (p256RoundMultiple p scalar) :=
  (kestrelP256NaturalScale_recursion.round kestrelP256AffineAdd_correct p scalar).symm

variable {Bls Tom : Type} {limbs coreCount L : Nat} {profile : Profile}
variable {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}
variable {wire : CanonicalSelectedBbsReadback r envelope input}

/-- In a selected SM round the source takes precisely the finite frame point
and the original integer `alpha`. -/
theorem kestrelP256Scale_preparedSM (frame : CanonicalSelectedEphFrame wire) (i : SMRound) :
    p256CanonicalCoordinates (p256RoundMultiple frame.points.noncePoint (frame.proof.responses.sm i).alpha) =
      kestrelP256NaturalScale (some (preparedNonceCoordinates frame))
        ((frame.proof.responses.sm i).alpha % p256Order) :=
  kestrelP256NaturalScale_recursion.preparedSM kestrelP256AffineAdd_correct frame i

/-- The selected H point is the source generator scale at the exact message
representative and Kestrel inverse of the nonce-x residue. -/
theorem kestrelP256Scale_preparedLink (frame : CanonicalSelectedEphFrame wire)
    (rows : RetainedEphPointRows Bls Tom limbs r.transfer.reps)
    (answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc)
    (messageHash : ByteArray → P256Scalar) (hPoint : Nat × Nat)
    (nonzero : (preparedNonceCoordinates frame).1 % p256Order ≠ 0)
    (sourceReturns : kestrelP256NaturalScale (p256CanonicalCoordinates p256Generator)
      (((messageHash frame.message).val * Nat.powMod ((preparedNonceCoordinates frame).1 % p256Order)
        (p256Order - 2) p256Order) % p256Order) = some hPoint) :
    (preparedLinkInputs frame rows answer messageHash hPoint).p256ScaleMatches := by
  let x := (preparedNonceCoordinates frame).1
  let a : P256Scalar := x
  have ha : a.val = x % p256Order := ZMod.val_natCast p256Order x
  have ha0 : a ≠ 0 := fun h => nonzero (ha.symm.trans (h ▸ ZMod.val_zero))
  have hInv := primeInverseWord_val (by decide : 2 < p256Order) a
  have hProduct : (x % p256Order * Nat.powMod (x % p256Order) (p256Order - 2) p256Order) % p256Order = 1 := by
    rw [← ha, hInv, ← ZMod.val_mul, mul_inv_cancel₀ ha0]
    exact (by decide : (1 : P256Scalar).val = 1)
  exact kestrelP256NaturalScale_recursion.preparedLink kestrelP256AffineAdd_correct frame rows answer
    messageHash _ hPoint nonzero hProduct sourceReturns

end DeviceBinding.AcceptedTranscript
