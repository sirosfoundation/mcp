-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import DeviceBinding.P256
public import Mathlib.Data.List.Forall2
import Mathlib.Tactic.LinearCombination

/-! # Folding transferred device-key limbs (A.7.2.2)

The verifier weights each coordinate's limb at index i by 2^(bx*i).
Given a Tom-256 opening of each commitment to the corresponding integer
limb, the fold opens to the two recomposed coordinates. The issuance bounds
and curve congruence make these the canonical coordinates of a finite point.
-/

@[expose] public section

namespace DeviceBinding

variable {Tom : Type*} [AddCommGroup Tom] [Module TomScalar Tom]

/-- Weighted sum for one coordinate, starting at the given limb index. -/
def foldTomAt (bx : ℕ) (i : ℕ) : List Tom → Tom
  | [] => 0
  | P :: ps => ((2 ^ (bx * i) : ℕ) : TomScalar) • P + foldTomAt bx (i + 1) ps

/-- `fold` from A.7.2.2, with each half starting at index zero. -/
def foldTom (bx : ℕ) (commitments : List Tom) : Tom × Tom :=
  let k := commitments.length / 2
  (foldTomAt bx 0 (commitments.take k), foldTomAt bx 0 (commitments.drop k))

def transferFoldedValues (bx k : ℕ) (limbs : List (ℕ × TomScalar)) : ℕ × ℕ :=
  let values := limbs.map Prod.fst
  let step := fun limb tail : ℕ => limb + 2 ^ bx * tail
  ((values.take k).foldr step 0, (values.drop k).foldr step 0)

def transferFoldedBlindings (bx k : ℕ) (limbs : List (ℕ × TomScalar)) : TomScalar × TomScalar :=
  let blindings := limbs.map Prod.snd
  let step := fun limb tail : TomScalar => limb + ((2 ^ bx : ℕ) : TomScalar) * tail
  ((blindings.take k).foldr step 0, (blindings.drop k).foldr step 0)

private def hornerTom (bx : ℕ) (commitments : List Tom) : Tom :=
  commitments.foldr (fun limb tail => limb + ((2 ^ bx : ℕ) : TomScalar) • tail) 0

private theorem foldTomAt_eq_smul_horner (bx i : ℕ) (commitments : List Tom) :
    foldTomAt bx i commitments = ((2 ^ (bx * i) : ℕ) : TomScalar) • hornerTom bx commitments := by
  induction commitments generalizing i with
  | nil => simp [foldTomAt, hornerTom]
  | cons P ps ih =>
    change ((2 ^ (bx * i) : ℕ) : TomScalar) • P + foldTomAt bx (i + 1) ps =
      ((2 ^ (bx * i) : ℕ) : TomScalar) • (P + ((2 ^ bx : ℕ) : TomScalar) • hornerTom bx ps)
    rw [ih, smul_add, ← mul_smul, Nat.mul_succ, pow_add, Nat.cast_mul]

private theorem hornerTom_opens (bx : ℕ) (GT HT : Tom) {commitments : List Tom}
    {limbs : List (ℕ × TomScalar)}
    (paired : List.Forall₂ (fun C limb => C = tomCommit GT HT ((limb.1 : TomScalar), limb.2))
      commitments limbs) :
    hornerTom bx commitments = tomCommit GT HT
      ((((limbs.map Prod.fst).foldr (fun limb tail => limb + 2 ^ bx * tail) 0 : ℕ) : TomScalar),
        (limbs.map Prod.snd).foldr (fun limb tail => limb + ((2 ^ bx : ℕ) : TomScalar) * tail) 0) := by
  induction paired with
  | nil => simp [hornerTom]
  | @cons C limb commitments limbs hC _ ih =>
    simp only [hornerTom, List.foldr_cons, List.map_cons] at ih ⊢
    rw [hC, ih, ← map_smul, ← map_add]
    congr 1
    apply Prod.ext
    · simp [Nat.cast_add, Nat.cast_mul, smul_eq_mul]
    · rfl

/-- A list of extracted Tom-256 openings gives the opening of the full verifier fold. -/
theorem foldTom_opens (bx : ℕ) (GT HT : Tom) {commitments : List Tom}
    {limbs : List (ℕ × TomScalar)}
    (paired : List.Forall₂ (fun C limb => C = tomCommit GT HT ((limb.1 : TomScalar), limb.2))
      commitments limbs) :
    let k := commitments.length / 2
    let xy := transferFoldedValues bx k limbs
    foldTom bx commitments = tomCommitPoint GT HT ((xy.1 : TomScalar), (xy.2 : TomScalar))
      (transferFoldedBlindings bx k limbs) := by
  let k := commitments.length / 2
  have hx := hornerTom_opens bx GT HT (List.forall₂_take k paired)
  have hy := hornerTom_opens bx GT HT (List.forall₂_drop k paired)
  dsimp only [foldTom, tomCommitPoint, transferFoldedValues, transferFoldedBlindings]
  simp only [foldTomAt_eq_smul_horner, Nat.mul_zero, pow_zero, Nat.cast_one, one_smul, List.map_take,
    List.map_drop] at hx hy ⊢
  exact Prod.ext hx hy

/-- The profile's natural-number curve congruence before reducing coordinates to the field. -/
def p256CurveCongruence (x y : ℕ) : Prop :=
  (y ^ 2 + 3 * x) % tomOrder = (x ^ 3 + p256BInteger) % tomOrder

theorem p256_equation_of_congruence {x y : ℕ} (h : p256CurveCongruence x y) :
    (y : TomScalar) ^ 2 = (x : TomScalar) ^ 3 - 3 * (x : TomScalar) + p256B := by
  have hc := (ZMod.natCast_eq_natCast_iff' (y ^ 2 + 3 * x) (x ^ 3 + p256BInteger) tomOrder).mpr h
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hc
  change (y : TomScalar) ^ 2 = (x : TomScalar) ^ 3 - 3 * (x : TomScalar) + (p256BInteger : TomScalar)
  linear_combination hc

def p256PointOfCongruence (x y : ℕ) (h : p256CurveCongruence x y) : P256Point :=
  p256PointOfEquation (x : TomScalar) (y : TomScalar) (p256_equation_of_congruence h)

/-- The verifier fold opens to a finite point with exactly the recomposed canonical integers. -/
theorem foldTransfer_toCanonicalP256 (bx : ℕ) (GT HT : Tom) {commitments : List Tom}
    {limbs : List (ℕ × TomScalar)}
    (paired : List.Forall₂ (fun C limb => C = tomCommit GT HT ((limb.1 : TomScalar), limb.2))
      commitments limbs)
    (hx : (transferFoldedValues bx (commitments.length / 2) limbs).1 < tomOrder)
    (hy : (transferFoldedValues bx (commitments.length / 2) limbs).2 < tomOrder)
    (hcurve : p256CurveCongruence (transferFoldedValues bx (commitments.length / 2) limbs).1
      (transferFoldedValues bx (commitments.length / 2) limbs).2) :
    let k := commitments.length / 2
    let xy := transferFoldedValues bx k limbs
    let Q := p256PointOfCongruence xy.1 xy.2 hcurve
    Q ≠ 0 ∧ p256CanonicalCoordinates Q = some xy ∧
      tomCommitPoint GT HT (p256AffineChordModel.coordinates Q) (transferFoldedBlindings bx k limbs) =
        foldTom bx commitments := by
  refine ⟨WeierstrassCurve.Affine.Point.some_ne_zero _, ?_, (foldTom_opens bx GT HT paired).symm⟩
  change some (((transferFoldedValues bx (commitments.length / 2) limbs).1 : TomScalar).val,
      ((transferFoldedValues bx (commitments.length / 2) limbs).2 : TomScalar).val) = _
  rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]

end DeviceBinding
