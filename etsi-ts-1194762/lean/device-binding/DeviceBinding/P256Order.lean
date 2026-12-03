-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.P256GeneratorOrder
import DeviceBinding.P256NoRoot
import Mathlib.SetTheory.Cardinal.NatCard

/-! # The P-256 and Tom-256 point groups

A point is determined by its x-coordinate and the choice between opposite
values of y, with a separate encoding for infinity. The resulting upper bound
places the group cardinality below three times the certified generator order.
A cubic with no root rules out points of order two, so the generator order
also annihilates the whole group.
-/

namespace DeviceBinding

namespace ShortCurveOrder

variable {p : Nat} [Fact p.Prime]

abbrev curve (b : ZMod p) : WeierstrassCurve.Affine (ZMod p) := ⟨0, 0, 0, -3, b⟩

private theorem negY (b x y : ZMod p) : (curve b).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY]

def ySide (y : ZMod p) : Bool := decide (y.val < (-y).val)

private theorem eq_of_side_eq_negSide (y : ZMod p) (h : ySide y = ySide (-y)) : y = -y := by
  have hlt : y.val < (-y).val ↔ (-y).val < y.val := by
    change decide (y.val < (-y).val) = decide ((-y).val < (- -y).val) at h
    rw [neg_neg] at h
    exact decide_eq_decide.mp h
  exact ZMod.val_injective p (by omega)

/-- Finite affine x-coordinate and the selected y sign, with a separate value at infinity. -/
def compress {b : ZMod p} : (curve b).Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, ySide y)

theorem compress_injective {b : ZMod p} : Function.Injective (compress (b := b)) := by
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
      rcases (curve b).Y_eq_of_X_eq h₁.1 h₂.1 hx with hy | hy
      · exact hy
      · rw [negY] at hy
        rw [hy] at hside
        exact hy.trans (eq_of_side_eq_negSide y₂ hside.symm).symm
    subst x₂
    subst y₂
    rfl

theorem finite (b : ZMod p) : Finite (curve b).Point :=
  Finite.of_injective compress compress_injective

private theorem card_bool : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The affine x-coordinate and one sign bit give a direct finite upper bound. -/
theorem card_le (b : ZMod p) : Nat.card (curve b).Point ≤ 2 * p + 1 := by
  have h := Nat.card_le_card_of_injective (compress (b := b)) compress_injective
  rw [Finite.card_option, Nat.card_prod, Nat.card_zmod, card_bool, Nat.mul_comm] at h
  exact h

/-- A nonzero point killed by two gives a root of the short-Weierstrass cubic. -/
theorem eq_zero_of_two_nsmul_eq_zero (b : ZMod p) (hChar : (2 : ZMod p) ≠ 0)
    (hRoot : ∀ x : ZMod p, x ^ 3 - 3 * x + b ≠ 0)
    (Q : (curve b).Point) (hTwo : (2 : Nat) • Q = 0) : Q = 0 := by
  cases Q with
  | zero => rfl
  | some x y hQ =>
    have hNeg : -(WeierstrassCurve.Affine.Point.some x y hQ) = .some x y hQ :=
      neg_eq_iff_add_eq_zero.mpr (by simpa only [two_nsmul] using hTwo)
    let ordinate : (curve b).Point → ZMod p
      | .zero => 0
      | .some _ value _ => value
    have hY := congrArg ordinate hNeg
    rw [WeierstrassCurve.Affine.Point.neg_some] at hY
    change (curve b).negY x y = y at hY
    rw [negY] at hY
    have hTwoY : (2 : ZMod p) * y = 0 := by
      rw [two_mul, ← neg_eq_iff_add_eq_zero]
      exact hY
    have hYZero := (mul_eq_zero.mp hTwoY).resolve_left hChar
    have hEquation := ((curve b).equation_iff x y).mp hQ.1
    have hRootAt : x ^ 3 - 3 * x + b = 0 := by
      simpa [hYZero, sub_eq_add_neg, neg_mul] using hEquation.symm
    exact (hRoot x hRootAt).elim

/-- Any point order that places the compression bound below its triple allows
    at most two cosets of the generated subgroup. -/
theorem card_eq_order_or_twice {b : ZMod p} {order : Nat} {generator : (curve b).Point}
    (hOrder : addOrderOf generator = order) (hBelow : 2 * p + 1 < order * 3) :
    Nat.card (curve b).Point = order ∨ Nat.card (curve b).Point = 2 * order := by
  let _ := finite b
  have hDiv : order ∣ Nat.card (curve b).Point := hOrder ▸ addOrderOf_dvd_natCard generator
  obtain ⟨m, hm⟩ := hDiv
  have hmBelow : m < 3 := Nat.lt_of_mul_lt_mul_left (hm ▸ (card_le b).trans_lt hBelow)
  have hmNonzero : m ≠ 0 := by
    intro hz
    rw [hz, Nat.mul_zero] at hm
    exact Nat.card_pos.ne' hm
  have hmCases : m = 1 ∨ m = 2 := by omega
  rcases hmCases with h | h
  · exact Or.inl (by simpa [h] using hm)
  · exact Or.inr (by simpa [h, Nat.mul_comm] using hm)

/-- Absence of rational two-torsion eliminates the possible cofactor of two. -/
theorem order_annihilates {b : ZMod p} {order : Nat} {generator : (curve b).Point}
    (hOrder : addOrderOf generator = order) (hBelow : 2 * p + 1 < order * 3)
    (hChar : (2 : ZMod p) ≠ 0) (hRoot : ∀ x : ZMod p, x ^ 3 - 3 * x + b ≠ 0)
    (Q : (curve b).Point) : order • Q = 0 := by
  let _ := finite b
  have hCard : Nat.card (curve b).Point • Q = 0 := card_nsmul_eq_zero'
  rcases card_eq_order_or_twice hOrder hBelow with h | h
  · simpa only [h] using hCard
  · apply eq_zero_of_two_nsmul_eq_zero b hChar hRoot
    rw [smul_smul, ← h]
    exact hCard

end ShortCurveOrder

/-- Finite P-256 x-coordinate and the selected y sign, with a separate value at infinity. -/
def p256Compress : P256Point → Option (TomScalar × Bool)
  | .zero => none
  | .some x y _ => some (x, ShortCurveOrder.ySide y)

theorem p256Compress_injective : Function.Injective p256Compress := by
  intro A B h
  apply ShortCurveOrder.compress_injective (b := p256B)
  cases A <;> cases B <;> exact h

/-- The affine x-coordinate and one sign bit give a direct finite upper bound. -/
theorem p256_card_le : Nat.card P256Point ≤ 2 * tomOrder + 1 := ShortCurveOrder.card_le p256B

/-- A nonzero point killed by two would give a root of the P-256 cubic. -/
theorem p256_eq_zero_of_two_nsmul_eq_zero
    (hRoot : ∀ x : TomScalar, x ^ 3 - 3 * x + p256B ≠ 0)
    (Q : P256Point) (hTwo : (2 : Nat) • Q = 0) : Q = 0 :=
  ShortCurveOrder.eq_zero_of_two_nsmul_eq_zero p256B (by decide) hRoot Q hTwo

/-- The generator order divides the group cardinality, and the compression bound
allows only one or two cosets of the generated subgroup. -/
theorem p256_card_eq_order_or_twice : Nat.card P256Point = p256Order ∨
    Nat.card P256Point = 2 * p256Order := by
  exact ShortCurveOrder.card_eq_order_or_twice p256Generator_order (by decide)

/-- All P-256 points are annihilated by the registered scalar modulus if the cubic has no root. -/
theorem p256_nsmul_order_of_no_cubic_root (hRoot : ∀ x : TomScalar, x ^ 3 - 3 * x + p256B ≠ 0)
    (Q : P256Point) : p256Order • Q = 0 :=
  ShortCurveOrder.order_annihilates p256Generator_order (by decide) (by decide) hRoot Q

/-- The order hypothesis for the socket's P-256 scalar action, for all curve points. -/
theorem p256_order_annihilates (Q : P256Point) : p256Order • Q = 0 :=
  p256_nsmul_order_of_no_cubic_root P256Cubic.no_root Q

end DeviceBinding
