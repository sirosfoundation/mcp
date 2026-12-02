-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import DeviceBinding.PrimeOrders
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.Ring

/-! # The P-256 affine curve and chord law (A.7.2.2)

The affine point type uses the P-256 base field, which is also the Tom-256
scalar field. P-256 scalar multiplication uses a distinct ring modulo the
P-256 group order. The scalar-action constructor takes the stated group
order property of P-256 as an explicit premise.
-/

@[expose] public section

namespace DeviceBinding

/-- Coefficient `b` of P-256. -/
def p256BInteger : ℕ := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

def p256B : TomScalar := (p256BInteger : TomScalar)

def p256Curve : WeierstrassCurve.Affine TomScalar := ⟨0, 0, 0, -3, p256B⟩

abbrev P256Point := p256Curve.Point
abbrev P256Scalar := ZMod p256Order

/-- Coordinates in the base field; the value at infinity is immaterial to chord proofs. -/
def p256Coordinates : P256Point → TomScalar × TomScalar
  | .zero => (0, 0)
  | .some x y _ => (x, y)

/-- Canonical integer coordinates as used by the device-key statement and ECDSA verification. -/
def p256CanonicalCoordinates : P256Point → Option (ℕ × ℕ)
  | .zero => none
  | .some x y _ => some (x.val, y.val)

theorem p256_discriminant_ne_zero : p256Curve.Δ ≠ 0 := by decide

/-- An affine solution of the profile's curve equation determines a finite P-256 point. -/
def p256PointOfEquation (x y : TomScalar)
    (h : y ^ 2 = x ^ 3 - 3 * x + p256B) : P256Point :=
  .some x y ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    p256_discriminant_ne_zero).mp (by
      apply (p256Curve.equation_iff x y).mpr
      change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + (-3) * x + p256B
      simpa only [zero_mul, add_zero, neg_mul, sub_eq_add_neg] using h))

/-- The P-256 base point used by A.7.2.2. -/
def p256Generator : P256Point :=
  p256PointOfEquation
    0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
    0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
    (by decide)

theorem p256Generator_ne_zero : p256Generator ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

def p256XModOrder (point : P256Point) : P256Scalar :=
  (((p256CanonicalCoordinates point).map Prod.fst).getD 0 : Nat)

/-- Mathlib's concrete short-Weierstrass P-256 addition has the profile's chord formulas. -/
noncomputable def p256AffineChordModel : AffineChordModel TomScalar P256Point where
  coordinates := p256Coordinates
  finite_injective := by
    intro A B hA hB hEq
    cases A with
    | zero => exact (hA rfl).elim
    | some xA yA _ =>
      cases B with
      | zero => exact (hB rfl).elim
      | some xB yB _ =>
        change (xA, yA) = (xB, yB) at hEq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        rfl
  addition := by
    intro A B hA hB hx
    cases A with
    | zero => exact (hA rfl).elim
    | some xA yA hCurveA =>
      cases B with
      | zero => exact (hB rfl).elim
      | some xB yB hCurveB =>
        change xA ≠ xB at hx
        have hslope : p256Curve.slope xA xB yA yB = (yB - yA) / (xB - xA) := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx, ← neg_sub yB yA, ← neg_sub xB xA, neg_div_neg_eq]
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := hCurveA) (h₂ := hCurveB) hx]
        refine ⟨WeierstrassCurve.Affine.Point.some_ne_zero _, hx, ?_, ?_⟩
        · simp only [p256Coordinates, WeierstrassCurve.Affine.addX, hslope]
          change _ + 0 * _ - 0 - xA - xB = _
          simp
        · simp only [p256Coordinates, WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY, hslope]
          change -((yB - yA) / (xB - xA) * (_ - xA) + yA) - 0 * _ - 0 = _
          ring

/-- The P-256 group action is defined by reducing integer multiplication modulo `n`. -/
noncomputable abbrev p256ScalarModule
    (order : ∀ Q : P256Point, p256Order • Q = 0) : Module P256Scalar P256Point :=
  AddCommGroup.zmodModule order

end DeviceBinding
