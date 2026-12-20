-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The signature recovered in A.7.2.12, NOTE 1

This is the group arithmetic after parsing P-256 points and verifying the
openings of their coordinate commitments. Scalars are in the group-order
field (Z/n for P-256). The function xModOrder reads the finite point's
x-coordinate modulo n. The verifier computes h from the bound device message
and r from K. The sigma protocols establishing the chord equations constitute
separate extraction obligations.
-/

@[expose] public section

namespace DeviceBinding

variable {F P : Type*} [Field F] [AddCommGroup P] [Module F P]

/-- ECDSA verification with the standard nonzero scalar and finite-point checks. -/
def SignatureValid (xModOrder : P → F) (G Q : P) (h r s : F) : Prop :=
  r ≠ 0 ∧ s ≠ 0 ∧
  let R := (h / s) • G + (r / s) • Q
  R ≠ 0 ∧ xModOrder R = r

/-- Two SM openings with different bits open U to alpha₀ K and V to
alpha₁ K. A verified chord gives W + V = U. -/
theorem smMultiplier {K W : P} {alpha₀ alpha₁ : F}
    (hchord : W + alpha₁ • K = alpha₀ • K) :
    (alpha₀ - alpha₁) • K = W := by
  rw [sub_smul, sub_eq_iff_eq_add, hchord]

/-- The nonidentity of W implies that the difference of the revealed
multipliers is nonzero. -/
theorem smMultiplier_ne_zero {K W : P} {alpha₀ alpha₁ : F}
    (hchord : W + alpha₁ • K = alpha₀ • K) (hW : W ≠ 0) : alpha₀ - alpha₁ ≠ 0 := by
  intro h
  have heq := smMultiplier hchord
  rw [h, zero_smul] at heq
  exact hW heq.symm

/-- The ECDSA verification point for the returned signature equals the public point K. -/
theorem recoveredSignaturePoint (xModOrder : P → F) {G Q K W : P} {h alpha₀ alpha₁ : F}
    (hW : W ≠ 0) (hr : xModOrder K ≠ 0)
    (link : Q + (h / xModOrder K) • G = W)
    (sm : W + alpha₁ • K = alpha₀ • K) :
    let r := xModOrder K
    let s := (alpha₀ - alpha₁) * r
    (h/s) • G + (r/s) • Q = K := by
  let z := alpha₀ - alpha₁
  let r := xModOrder K
  have hz : z ≠ 0 := smMultiplier_ne_zero sm hW
  have hr' : r ≠ 0 := hr
  have h1 : h / (z * r) = z⁻¹ * (h / r) := by field_simp
  have h2 : r / (z * r) = z⁻¹ := by field_simp
  have extract : z • K = W := smMultiplier sm
  change (h / (z*r)) • G + (r / (z*r)) • Q = K
  rw [h1, h2, mul_smul, ← smul_add, add_comm, link, ← extract,
    ← mul_smul, inv_mul_cancel₀ hz, one_smul]

/-- ECDSA verification of the signature from the link and SM point equations. -/
theorem recoveredSignatureValid (xModOrder : P → F) {G Q K W : P} {h alpha₀ alpha₁ : F}
    (hK : K ≠ 0) (hW : W ≠ 0) (hr : xModOrder K ≠ 0)
    (link : Q + (h / xModOrder K) • G = W)
    (sm : W + alpha₁ • K = alpha₀ • K) :
    SignatureValid xModOrder G Q h (xModOrder K) ((alpha₀ - alpha₁) * xModOrder K) := by
  have point := recoveredSignaturePoint xModOrder hW hr link sm
  refine ⟨hr, mul_ne_zero (smMultiplier_ne_zero sm hW) hr, ?_, ?_⟩
  · exact fun h0 => hK (point.symm.trans h0)
  · exact congrArg xModOrder point

end DeviceBinding
