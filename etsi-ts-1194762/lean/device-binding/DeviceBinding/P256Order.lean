-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.P256GeneratorOrder
import DeviceBinding.P256NoRoot
import Mathlib.SetTheory.Cardinal.NatCard

/-! # The cardinality of the P-256 point group

A point is determined by its x-coordinate and the choice between opposite
values of y, with a separate encoding for infinity. The resulting upper bound
places the group cardinality below three times the certified generator order.
A cubic with no root rules out points of order two, so the generator order
also annihilates the whole group.
-/

namespace DeviceBinding

private theorem p256_negY (x y : TomScalar) : p256Curve.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, p256Curve]

private def ySide (y : TomScalar) : Bool := decide (y.val < (-y).val)

private theorem eq_of_side_eq_negSide (y : TomScalar) (h : ySide y = ySide (-y)) : y = -y := by
  have hlt : y.val < (-y).val ↔ (-y).val < y.val := by
    change decide (y.val < (-y).val) = decide ((-y).val < (- -y).val) at h
    rw [neg_neg] at h
    exact decide_eq_decide.mp h
  exact ZMod.val_injective tomOrder (by omega)

/-- Finite affine x-coordinate and the selected y sign, with a separate value at infinity. -/
def p256Compress : P256Point → Option (TomScalar × Bool)
  | .zero => none
  | .some x y _ => some (x, ySide y)

theorem p256Compress_injective : Function.Injective p256Compress := by
  intro A B h
  cases A <;> cases B
  · rfl
  · cases h
  · cases h
  · rename_i x₁ y₁ h₁ x₂ y₂ h₂
    have hc : (x₁, ySide y₁) = (x₂, ySide y₂) := Option.some.inj h
    have hx : x₁ = x₂ := congrArg Prod.fst hc
    have hside : ySide y₁ = ySide y₂ := congrArg Prod.snd hc
    have hy : y₁ = y₂ := by
      rcases p256Curve.Y_eq_of_X_eq h₁.1 h₂.1 hx with hy | hy
      · exact hy
      · rw [p256_negY] at hy
        rw [hy] at hside
        exact hy.trans (eq_of_side_eq_negSide y₂ hside.symm).symm
    subst x₂
    subst y₂
    rfl

private local instance : Finite P256Point := Finite.of_injective p256Compress p256Compress_injective

private theorem card_bool : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The affine x-coordinate and one sign bit give a direct finite upper bound. -/
theorem p256_card_le : Nat.card P256Point ≤ 2 * tomOrder + 1 := by
  have h := Nat.card_le_card_of_injective p256Compress p256Compress_injective
  rw [Finite.card_option, Nat.card_prod, Nat.card_zmod, card_bool, Nat.mul_comm] at h
  exact h

/-- A nonzero point killed by two would give a root of the P-256 cubic. -/
theorem p256_eq_zero_of_two_nsmul_eq_zero
    (hRoot : ∀ x : TomScalar, x ^ 3 - 3 * x + p256B ≠ 0)
    (Q : P256Point) (hTwo : (2 : Nat) • Q = 0) : Q = 0 := by
  cases Q with
  | zero => rfl
  | some x y hQ =>
    have hNeg : -(WeierstrassCurve.Affine.Point.some x y hQ) = .some x y hQ :=
      neg_eq_iff_add_eq_zero.mpr (by simpa only [two_nsmul] using hTwo)
    have hY := congrArg (fun P => (p256Coordinates P).2) hNeg
    rw [WeierstrassCurve.Affine.Point.neg_some] at hY
    change p256Curve.negY x y = y at hY
    rw [p256_negY] at hY
    have hTwoY : (2 : TomScalar) * y = 0 := by
      rw [two_mul, ← neg_eq_iff_add_eq_zero]
      exact hY
    have hYZero := (mul_eq_zero.mp hTwoY).resolve_left (by decide : (2 : TomScalar) ≠ 0)
    have hEquation := (p256Curve.equation_iff x y).mp hQ.1
    have hRootAt : x ^ 3 - 3 * x + p256B = 0 := by
      simpa [p256Curve, hYZero, sub_eq_add_neg, neg_mul] using hEquation.symm
    exact (hRoot x hRootAt).elim

/-- The generator order divides the group cardinality, and the compression bound
allows only one or two cosets of the generated subgroup. -/
theorem p256_card_eq_order_or_twice : Nat.card P256Point = p256Order ∨
    Nat.card P256Point = 2 * p256Order := by
  have hBelow : Nat.card P256Point < p256Order * 3 :=
    p256_card_le.trans_lt (by decide : 2 * tomOrder + 1 < p256Order * 3)
  have hDiv : p256Order ∣ Nat.card P256Point := p256Generator_order ▸ addOrderOf_dvd_natCard p256Generator
  obtain ⟨m, hm⟩ := hDiv
  have hmBelow : m < 3 := Nat.lt_of_mul_lt_mul_left (hm ▸ hBelow)
  have hmNonzero : m ≠ 0 := by
    intro hz
    rw [hz, Nat.mul_zero] at hm
    exact Nat.card_pos.ne' hm
  have hmCases : m = 1 ∨ m = 2 := by omega
  rcases hmCases with h | h
  · exact Or.inl (by simpa [h] using hm)
  · exact Or.inr (by simpa [h, Nat.mul_comm] using hm)

/-- All P-256 points are annihilated by the registered scalar modulus if the cubic has no root. -/
theorem p256_nsmul_order_of_no_cubic_root (hRoot : ∀ x : TomScalar, x ^ 3 - 3 * x + p256B ≠ 0)
    (Q : P256Point) : p256Order • Q = 0 := by
  have hCard : Nat.card P256Point • Q = 0 := card_nsmul_eq_zero'
  rcases p256_card_eq_order_or_twice with h | h
  · simpa only [h] using hCard
  · apply p256_eq_zero_of_two_nsmul_eq_zero hRoot
    rw [smul_smul, ← h]
    exact hCard

/-- The order hypothesis for the socket's P-256 scalar action, for all curve points. -/
theorem p256_order_annihilates (Q : P256Point) : p256Order • Q = 0 :=
  p256_nsmul_order_of_no_cubic_root P256Cubic.no_root Q

end DeviceBinding
