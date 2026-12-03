-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.SharedOpening
import Mathlib.Tactic.Module

/-!
# BBS group equations with one committed disclosure

The group equations are ProofInit, ProofFinalize, and ProofVerifyInit for the BBS entry of
BBS plus one date proof. Public generators, indexes, the domain, and disclosed messages enter
through `Bv`, `H`, and `index`. The key is modeled by its G2 point. A valid witness includes the
issuer exponent for its relation, though the prover equations use the issued signature and do
not read that exponent. Byte parsing, key validation, and framing are upstream premises.
-/

open OracleComp OracleSpec

namespace Socket.BbsDate

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u : ℕ}

abbrev Nonzero (A : Type) [Zero A] := {a : A // a ≠ 0}

/-- All public inputs used in the group-level core for one committed hidden scalar. -/
structure Statement (F G G₂ : Type) [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup G₂] [Module F G₂] (u : ℕ) where
  Bv : G
  H : Fin (u + 1) → G
  index : Fin (u + 1)
  Y₀ : G
  Y₁ : G
  C : G
  bp₂ : G₂
  pk : G₂
  bp₂_nonzero : bp₂ ≠ 0
  cyclic : ∀ a : Nonzero G, Function.Bijective (fun z : F => z • a.val)

/-- The issued signature, the hidden scalars, and the opening of the committed scalar. -/
structure Witness (F G : Type) (u : ℕ) where
  A : G
  e : F
  x : F
  msg : Fin (u + 1) → F
  opening : F

/-- Masks and responses use the same scalar shape. -/
@[ext] structure Scalars (F : Type) (u : ℕ) where
  e : F
  r₁ : F
  r₃ : F
  m : Fin (u + 1) → F
  s : F

/-- The signer-randomizer pair after the pre-challenge zero check. -/
abbrev Randomizers (F : Type) [Zero F] := Nonzero F × Nonzero F
abbrev Tape (F : Type) [Zero F] (u : ℕ) := Randomizers F × Scalars F u

/-- Public first-message points sent to the challenge function, before response filtering. -/
@[ext] structure First (G : Type) where
  Abar : G
  Bbar : G
  D : G
  T₁ : G
  T₂ : G
  Ct : G

/-- A compact proof carries the randomized points, the responses and the challenge. -/
abbrev Proof (F G : Type) (u : ℕ) := G × G × G × Scalars F u × F

/-- The sum over all hidden scalars. -/
def hiddenSum (s : Statement F G G₂ u) (m : Fin (u + 1) → F) : G := ∑ j, m j • s.H j

/-- The signed BBS group point. -/
def signedPoint (s : Statement F G G₂ u) (w : Witness F G u) : G := s.Bv + hiddenSum s w.msg

/-- Static issuance and validation before the commitment is opened. -/
structure Issued (s : Statement F G G₂ u) (w : Witness F G u) : Prop where
  signature_nonzero : w.A ≠ 0
  e_nonzero : w.e ≠ 0
  x_nonzero : w.x ≠ 0
  signed_nonzero : signedPoint s w ≠ 0
  signature_eq : (w.x + w.e) • w.A = signedPoint s w
  key_eq : w.x • s.bp₂ = s.pk

/-- The issued signature and the opening of the committed hidden message. -/
structure Related (s : Statement F G G₂ u) (w : Witness F G u) : Prop extends Issued s w where
  commitment_nonzero : s.C ≠ 0
  commitment_eq : w.msg s.index • s.Y₀ + w.opening • s.Y₁ = s.C

/-- The two randomized points that determine the randomizers given a witness. -/
def points (s : Statement F G G₂ u) (w : Witness F G u) (r : Randomizers F) : G × G :=
  ((r.1.val * r.2.val) • w.A, r.2.val • signedPoint s w)

/-- ProofInit's points with the group and vector checks satisfied. -/
def first (s : Statement F G G₂ u) (w : Witness F G u) (t : Tape F u) : First G where
  Abar := (points s w t.1).1
  D := (points s w t.1).2
  Bbar := t.1.1.val • (points s w t.1).2 - w.e • (points s w t.1).1
  T₁ := t.2.e • (points s w t.1).1 + t.2.r₁ • (points s w t.1).2
  T₂ := t.2.r₃ • (points s w t.1).2 + hiddenSum s t.2.m
  Ct := t.2.m s.index • s.Y₀ + t.2.s • s.Y₁

/-- The response offsets with their signs from ProofFinalize. -/
def offsets (w : Witness F G u) (r : Randomizers F) (c : F) : Scalars F u where
  e := w.e * c
  r₁ := -(r.1.val * c)
  r₃ := -(r.2.val⁻¹ * c)
  m j := w.msg j * c
  s := w.opening * c

/-- The response masks before serialization's nonzero checks. -/
def responses (w : Witness F G u) (t : Tape F u) (c : F) : Scalars F u where
  e := t.2.e + (offsets w t.1 c).e
  r₁ := t.2.r₁ + (offsets w t.1 c).r₁
  r₃ := t.2.r₃ + (offsets w t.1 c).r₃
  m j := t.2.m j + (offsets w t.1 c).m j
  s := t.2.s + (offsets w t.1 c).s

/-- The three original first-message points reconstructed by ProofVerifyInit. -/
def recoverFirst (s : Statement F G G₂ u) (Abar Bbar D : G) (c : F) (z : Scalars F u) : First G where
  Abar := Abar
  Bbar := Bbar
  D := D
  T₁ := c • Bbar + z.e • Abar + z.r₁ • D
  T₂ := c • s.Bv + z.r₃ • D + hiddenSum s z.m
  Ct := z.m s.index • s.Y₀ + z.s • s.Y₁ - c • s.C

/-- The nonzero checks of ProofFinalize and the compact BBS serialization. -/
def Accepts (s : Statement F G G₂ u) (a : First G) (c : F) (z : Scalars F u) : Prop :=
  a.Abar ≠ 0 ∧ a.Bbar ≠ 0 ∧ a.D ≠ 0 ∧ s.C ≠ 0 ∧ c ≠ 0 ∧ z.e ≠ 0 ∧ z.r₁ ≠ 0 ∧
  z.r₃ ≠ 0 ∧ (∀ j, z.m j ≠ 0) ∧ z.s ≠ 0

private theorem bbar_eq (s : Statement F G G₂ u) (w : Witness F G u) (h : Related s w)
    (t : Tape F u) : (first s w t).Bbar = w.x • (points s w t.1).1 := by
  simp only [first, points, ← h.signature_eq]
  module

/-- The first message is reconstructible from the unfiltered responses, including rejected
challenge-response pairs. The reconstructed `Bbar` uses the issuer exponent. -/
theorem recoverFirst_responses (s : Statement F G G₂ u) (w : Witness F G u) (h : Related s w)
    (t : Tape F u) (c : F) :
    recoverFirst s (points s w t.1).1 (w.x • (points s w t.1).1) (points s w t.1).2 c
      (responses w t c) = first s w t := by
  have hb := bbar_eq s w h t
  rw [← hb]
  apply First.ext
  · rfl
  · rfl
  · rfl
  · simp only [recoverFirst, first, responses, offsets]
    module
  · have hs : hiddenSum s (responses w t c).m = hiddenSum s t.2.m + c • hiddenSum s w.msg := by
      simp only [hiddenSum, responses, offsets, add_smul, Finset.sum_add_distrib, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, mul_comm]
    have hd : (t.1.2.val⁻¹ * c) • (points s w t.1).2 = c • signedPoint s w := by
      rw [mul_comm, mul_smul]
      simp only [points, smul_smul, inv_mul_cancel₀ t.1.2.property, one_smul]
    simp only [recoverFirst, first, hs]
    simp only [responses, offsets, add_smul, neg_smul, hd, signedPoint, smul_add]
    abel
  · simp only [recoverFirst, first, responses, offsets, ← h.commitment_eq]
    module

end Socket.BbsDate
