-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.CommitmentOpening
import Mathlib.Tactic.Module

/-!
# The date-range prover at fixed public bounds and bases

The group equations are those of A.7.3.3 and A.7.3.4. `n + 1` is the number of digits. The
statement contains the shifted commitment `C′ = D − lo · Y₀` and the public bases. The witness
contains the selected bits and the opening of `D`. In the socket's two-entry experiment this
opening is shared with the BBS entry. Date-to-digit conversion and octet handling precede this
model. In particular, it models the successful framing path on a valid date and bounds.
-/

open OracleComp OracleSpec

namespace Socket.DateRange

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {n : ℕ}

abbrev Digits (n : ℕ) (A : Type) := Fin (n + 1) → A
abbrev Masks (F : Type) (n : ℕ) := Digits n (F × F × F)
abbrev Tape (F : Type) (n : ℕ) := (Fin n → F) × Masks F n

/-- The public group-level data for one range proof. -/
structure Statement (F G : Type) [Field F] [AddCommGroup G] [Module F G] (n : ℕ) where
  Y₀ : G
  Y₁ : G
  Cprime : G
  bases : Digits n F
  last_nonzero : bases (Fin.last n) ≠ 0
  cyclic : Function.Bijective (fun o : F => o • Y₁)

/-- Bits fixed by the honest date representation, with the original commitment opening. -/
structure Witness (F : Type) (n : ℕ) where
  bits : Digits n Bool
  opening : F

/-- All three vectors used in the hash input. -/
@[ext] structure First (G : Type) (n : ℕ) where
  D : Digits n G
  A : Digits n G
  B : Digits n G

/-- The scalar value of each bit. -/
def Witness.bit (w : Witness F n) (i : Fin (n + 1)) : F := if w.bits i then 1 else 0

/-- The public linear constraint on a digit vector. -/
def weighted {V : Type} [AddCommGroup V] [Module F V] (β : Digits n F) (z : Digits n V) : V :=
  ∑ i, β i • z i

/-- Set the last coordinate to the unique value satisfying the required weighted sum. -/
def fillLast {V : Type} [AddCommGroup V] [Module F V] (β : Digits n F)
    (target : V) (initial : Fin n → V) : Digits n V :=
  Fin.snoc initial ((β (Fin.last n))⁻¹ • (target - ∑ i, β i.castSucc • initial i))

/-- The filled vector satisfies the weighted sum, also in the one-digit case. -/
theorem weighted_fillLast {V : Type} [AddCommGroup V] [Module F V] (β : Digits n F)
    (hβ : β (Fin.last n) ≠ 0) (target : V) (initial : Fin n → V) :
    weighted β (fillLast β target initial) = target := by
  rw [weighted, Fin.sum_univ_castSucc]
  simp only [fillLast, Fin.snoc_castSucc, Fin.snoc_last, ← mul_smul,
    mul_inv_cancel₀ hβ, one_smul, add_sub_cancel]

/-- The public sum and the initial of a digit vector determine its last coordinate. -/
theorem fillLast_weighted {V : Type} [AddCommGroup V] [Module F V] (β : Digits n F)
    (hβ : β (Fin.last n) ≠ 0) (z : Digits n V) :
    fillLast β (weighted β z) (Fin.init z) = z := by
  rw [weighted, Fin.sum_univ_castSucc]
  simp only [fillLast, Fin.init, add_sub_cancel_left, ← mul_smul, inv_mul_cancel₀ hβ, one_smul]
  exact Fin.snoc_init_self z

/-- The shifted date and the shared opening explain the public shifted commitment. -/
def Related (s : Statement F G n) (w : Witness F n) : Prop :=
  weighted s.bases w.bit • s.Y₀ + w.opening • s.Y₁ = s.Cprime

/-- First choose `n` independent scalar openings and use the public bases to set the last. -/
def digitOpenings (s : Statement F G n) (w : Witness F n) (o : Fin n → F) : Digits n F :=
  fillLast s.bases w.opening o

/-- The prover's digit commitments. -/
def digitCommitments (s : Statement F G n) (w : Witness F n) (o : Fin n → F) : Digits n G :=
  fun i => w.bit i • s.Y₀ + digitOpenings s w o i • s.Y₁

/-- The first message from the prover's three masks at each digit. -/
def first (s : Statement F G n) (w : Witness F n) (t : Tape F n) : First G n where
  D := digitCommitments s w t.1
  A := fun i => (t.2 i).1 • s.Y₀ + (t.2 i).2.1 • s.Y₁
  B := fun i => (t.2 i).1 • digitCommitments s w t.1 i + (t.2 i).2.2 • s.Y₁

/-- The additive response offset for `ρ`, `σ`, and `τ`. -/
def responseOffset (s : Statement F G n) (w : Witness F n) (o : Fin n → F) (c : F) : Masks F n :=
  fun i => (c * w.bit i, c * digitOpenings s w o i, c * ((1 - w.bit i) * digitOpenings s w o i))

/-- The challenge response at each digit is its mask plus the corresponding offset. -/
def respond (s : Statement F G n) (w : Witness F n) (t : Tape F n) (c : F) : Masks F n :=
  fun i => t.2 i + responseOffset s w t.1 c i

/-- Reconstruct the verifier's first message from its digit commitments and responses. -/
def recoverFirst (s : Statement F G n) (c : F) (D : Digits n G) (z : Masks F n) : First G n where
  D := D
  A := fun i => (z i).1 • s.Y₀ + (z i).2.1 • s.Y₁ - c • D i
  B := fun i => ((z i).1 - c) • D i + (z i).2.2 • s.Y₁

/-- RP-5's public support equation. -/
theorem weighted_digitCommitments (s : Statement F G n) (w : Witness F n)
    (h : Related s w) (o : Fin n → F) : weighted s.bases (digitCommitments s w o) = s.Cprime := by
  calc
    _ = weighted s.bases w.bit • s.Y₀ + weighted s.bases (digitOpenings s w o) • s.Y₁ := by
      simp only [weighted, digitCommitments, smul_add, ← mul_smul, Finset.sum_add_distrib,
        Finset.sum_smul, smul_eq_mul]
    _ = _ := by
      rw [digitOpenings, weighted_fillLast s.bases s.last_nonzero]
      exact h

/-- The valid bits make the public verifier reconstruction equal the actual first message. -/
theorem recoverFirst_respond (s : Statement F G n) (w : Witness F n) (t : Tape F n) (c : F) :
    recoverFirst s c (digitCommitments s w t.1) (respond s w t c) = first s w t := by
  apply First.ext
  · rfl
  · funext i
    simp only [recoverFirst, respond, responseOffset, Prod.fst_add, Prod.snd_add,
      digitCommitments, first]
    module
  · funext i
    cases h : w.bits i <;>
      simp only [recoverFirst, respond, responseOffset, Prod.fst_add, Prod.snd_add,
        digitCommitments, first, Witness.bit, h, Bool.false_eq_true, ite_false, ite_true, mul_zero,
        mul_one, sub_zero, sub_self, zero_smul, one_smul, zero_add, add_zero] <;> module

end Socket.DateRange
