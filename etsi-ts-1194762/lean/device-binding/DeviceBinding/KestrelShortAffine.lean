-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.P256SourceScaleTransport

namespace DeviceBinding.KestrelShortAffine

variable {modulus : Nat} [Fact modulus.Prime]

def curve (b : ZMod modulus) : WeierstrassCurve.Affine (ZMod modulus) := ⟨0, 0, 0, -3, b⟩

def coordinates (b : ZMod modulus) : (curve b).Point → Option (Nat × Nat)
  | .zero => none
  | .some x y _ => some (x.val, y.val)

private def affineAddWord (modulus : Nat) (x y : Nat) : Nat := (x + y) % modulus
private def affineMulWord (modulus : Nat) (x y : Nat) : Nat := (x * y) % modulus
private def affineSubWord (modulus : Nat) (x y : Nat) : Nat := (((x : Int) - y) % (modulus : Int)).toNat
private def affineDivWord (modulus : Nat) (x y : Nat) : Nat := affineMulWord modulus x (Nat.powMod y (modulus - 2) modulus)

private theorem affineAddWord_val (x y : (ZMod modulus)) : affineAddWord modulus x.val y.val = (x + y).val :=
  (ZMod.val_add x y).symm

private theorem affineMulWord_val (x y : (ZMod modulus)) : affineMulWord modulus x.val y.val = (x * y).val :=
  (ZMod.val_mul x y).symm

private theorem affineSubWord_val (x y : (ZMod modulus)) : affineSubWord modulus x.val y.val = (x - y).val := by
  have h := ZMod.val_intCast (n := modulus) ((x.val : Int) - y.val)
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
  exact (congrArg Int.toNat h).symm

theorem primeInverseWord_val {p : Nat} [Fact p.Prime] (large : 2 < p) (y : ZMod p) :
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

private theorem affineDivWord_val (large : 3 < modulus) (x y : (ZMod modulus)) : affineDivWord modulus x.val y.val = (x / y).val := by
  rw [affineDivWord, primeInverseWord_val (by omega : 2 < modulus), affineMulWord_val, div_eq_mul_inv]

/-- The guarded Kestrel `curve-group-+` formulas at the registered prime-field
parameters of a short curve with coefficient -3. The result uses the `ep-from-ecurve` coordinate convention. -/
def add (modulus : Nat) : (Option (Nat × Nat)) → (Option (Nat × Nat)) → (Option (Nat × Nat))
  | none, p => p
  | p, none => p
  | some (x₁, y₁), some (x₂, y₂) =>
    if x₁ = x₂ then
      if affineAddWord modulus y₁ y₂ = 0 then none else
        let slope := affineDivWord modulus (affineAddWord modulus (affineMulWord modulus 3 (affineMulWord modulus x₁ x₁)) (modulus - 3))
          (affineMulWord modulus 2 y₁)
        let x₃ := affineSubWord modulus (affineMulWord modulus slope slope) (affineMulWord modulus 2 x₁)
        some (x₃, affineSubWord modulus (affineMulWord modulus slope (affineSubWord modulus x₁ x₃)) y₁)
    else
      let slope := affineDivWord modulus (affineSubWord modulus y₂ y₁) (affineSubWord modulus x₂ x₁)
      let x₃ := affineSubWord modulus (affineSubWord modulus (affineMulWord modulus slope slope) x₁) x₂
      some (x₃, affineSubWord modulus (affineMulWord modulus slope (affineSubWord modulus x₁ x₃)) y₁)

variable (b : ZMod modulus)

open WeierstrassCurve.Affine in
private theorem negY_eq (x y : (ZMod modulus)) : (curve b).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, curve]

private theorem three_val (large : 3 < modulus) : (3 : (ZMod modulus)).val = 3 := ZMod.val_natCast_of_lt large
private theorem two_val (large : 3 < modulus) : (2 : (ZMod modulus)).val = 2 := ZMod.val_natCast_of_lt (by omega : 2 < modulus)
private theorem neg_three_val (large : 3 < modulus) : (-3 : (ZMod modulus)).val = modulus - 3 := by
  have nonzero : (3 : ZMod modulus) ≠ 0 := by
    intro hz
    have he := three_val large
    rw [hz, ZMod.val_zero] at he
    contradiction
  let _ : NeZero (3 : ZMod modulus) := ⟨nonzero⟩
  rw [ZMod.val_neg_of_ne_zero, three_val large]

open WeierstrassCurve.Affine in
private theorem addX_eq (x₁ x₂ slope : (ZMod modulus)) :
    (curve b).addX x₁ x₂ slope = slope * slope - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX, curve, pow_two]

open WeierstrassCurve.Affine in
private theorem addY_eq (x₁ x₂ y₁ slope : (ZMod modulus)) :
    (curve b).addY x₁ x₂ y₁ slope = slope * (x₁ - (curve b).addX x₁ x₂ slope) - y₁ := by
  simp only [addY, negY, negAddY, curve]
  ring

/-- Canonical identity, inverse, distinct-x and tangent cases of the source
formulas coincide with the native group on admitted points. -/
theorem add_correct (large : 3 < modulus) (a c : (curve b).Point) :
    add modulus ((coordinates b) a) ((coordinates b) c) =
      (coordinates b) (a + c) := by
  cases a with
  | zero => rw [show (WeierstrassCurve.Affine.Point.zero : (curve b).Point) = 0 from rfl, zero_add]; rfl
  | some x₁ y₁ h₁ =>
    cases c with
    | zero => rw [show (WeierstrassCurve.Affine.Point.zero : (curve b).Point) = 0 from rfl, add_zero]; rfl
    | some x₂ y₂ h₂ =>
      simp only [coordinates, add]
      by_cases hx : x₁ = x₂
      · subst x₂
        rw [ite_eq_left rfl, affineAddWord_val]
        by_cases hy : y₁ = (curve b).negY x₁ y₂
        · have hSum : y₁ + y₂ = 0 := by rw [hy, negY_eq, neg_add_cancel]
          rw [hSum, ZMod.val_zero, ite_eq_left rfl, WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy]
        · have hSum : y₁ + y₂ ≠ 0 := by
            intro hz
            apply hy
            rw [negY_eq]
            exact eq_neg_of_add_eq_zero_left hz
          have hVal : (y₁ + y₂).val ≠ 0 := fun h => hSum (ZMod.val_injective modulus (h.trans ZMod.val_zero.symm))
          rw [ite_eq_right hVal, WeierstrassCurve.Affine.Point.add_of_Y_ne hy]
          have hSlope : (curve b).slope x₁ x₁ y₁ y₂ = (3 * (x₁ * x₁) + -3) / (y₁ + y₁) := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, negY_eq]
            simp only [curve, mul_zero, zero_mul, add_zero, sub_zero, pow_two, sub_neg_eq_add]
          rw [← neg_three_val large]
          simp only [← three_val large, ← two_val large, affineMulWord_val, affineAddWord_val, affineDivWord_val large, affineSubWord_val,
            addY_eq, addX_eq, two_mul, ← hSlope, sub_sub]
      · rw [ite_eq_right (fun h => hx (ZMod.val_injective modulus h)), WeierstrassCurve.Affine.Point.add_of_X_ne hx]
        have hSlope : (curve b).slope x₁ x₂ y₁ y₂ = (y₂ - y₁) / (x₂ - x₁) := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx, ← neg_sub y₂ y₁, ← neg_sub x₂ x₁, neg_div_neg_eq]
        simp only [affineSubWord_val, affineMulWord_val, affineDivWord_val large, ← hSlope,
          addY_eq, addX_eq]

open DeviceBinding.AcceptedTranscript

/-- The guarded Kestrel `curve-scalar-*` recursion with canonical coordinates.
Callers reduce the scalar modulo the order of the chosen group. -/
def naturalScale (modulus : Nat) (point : P256SourceCoordinates) (scalar : Nat) : P256SourceCoordinates :=
  if scalar = 0 then none else
    if scalar = 1 then point else
      if scalar % 2 = 0 then
        let half := naturalScale modulus point (scalar / 2)
        add modulus half half
      else add modulus point (naturalScale modulus point (scalar - 1))
termination_by scalar
decreasing_by all_goals omega

theorem naturalScale_recursion (modulus : Nat) : P256SourceScaleRecursion (add modulus) (naturalScale modulus) := by
  constructor
  · intro p
    rw [naturalScale, ite_eq_left rfl]
  · intro p
    rw [naturalScale, ite_eq_right (by decide : (1 : Nat) ≠ 0), ite_eq_left rfl]
  · intro p m hm
    rw [naturalScale, ite_eq_right (by omega : 2 * m ≠ 0), ite_eq_right (by omega : 2 * m ≠ 1),
      ite_eq_left (show 2 * m % 2 = 0 by omega), show 2 * m / 2 = m by omega]
  · intro p m hm
    rw [naturalScale, ite_eq_right (by omega : 2 * m + 1 ≠ 0), ite_eq_right (by omega : 2 * m + 1 ≠ 1),
      ite_eq_right (show (2 * m + 1) % 2 ≠ 0 by omega), Nat.add_sub_cancel]

theorem scale_correct (large : 3 < modulus) (p : (curve b).Point) (n : Nat) :
    naturalScale modulus (coordinates b p) n = coordinates b (n • p) := by
  have program := naturalScale_recursion modulus
  have addCorrect := add_correct b large
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      rw [program.zero, zero_nsmul]
      rfl
    by_cases ho : n = 1
    · subst n
      rw [program.one, one_nsmul]
    let m := n / 2
    have positive : 0 < m := by dsimp [m]; omega
    by_cases hEven : n % 2 = 0
    · have hForm : n = 2 * m := by dsimp [m]; omega
      have hm : m < n := by omega
      rw [hForm, program.even _ _ positive, ih m hm, addCorrect, two_mul, add_nsmul]
    · have hForm : n = 2 * m + 1 := by dsimp [m]; omega
      have hm : 2 * m < n := by omega
      rw [hForm, program.odd _ _ positive, ih (2 * m) hm, addCorrect, add_nsmul,
        one_nsmul, add_comm p]
/-- Kestrel's affine negation uses the canonical residue of the negated ordinate. -/
def negate (modulus : Nat) : Option (Nat × Nat) → Option (Nat × Nat)
  | none => none
  | some (x, y) => some (x, affineSubWord modulus 0 y)

theorem negate_correct (p : (curve b).Point) :
    negate modulus (coordinates b p) = coordinates b (-p) := by
  cases p with
  | zero => rfl
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [coordinates, negate]
    rw [← ZMod.val_zero (n := modulus), affineSubWord_val, zero_sub, negY_eq]

end DeviceBinding.KestrelShortAffine
