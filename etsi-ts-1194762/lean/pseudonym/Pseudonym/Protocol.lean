-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Contract
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.List.Forall2
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
The one-round pseudonym relation of A.7.4, after parameter validation and point decoding.
A proof's public pseudonym is part of the statement. Binding the octets that determine the
statement and the verifier scope is a separate premise (PM-7). Both the Pedersen commitments
and the pseudonym are components of one linear map of the same ordered openings.
-/

namespace Pseudonym

open Socket Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}

abbrev Openings (F : Type) (k : ℕ) := Fin k → F × F
abbrev First (G : Type) (k : ℕ) := (Fin k → G) × G
abbrev Proof (F : Type) (k : ℕ) := F × Openings F k

structure Statement (F G : Type) (k : ℕ) where
  op : G
  z : F
  bp1 : G
  commits : Fin k → G
  nym : G

/-- Evaluation points may include zero; the constant coefficient always has weight one. -/
def Statement.bases (s : Statement F G k) (i : Fin k) : G := s.z ^ i.val • s.op

def polynomialValue (z : F) (v : Fin k → F) : F := ∑ i, v i * z ^ i.val

def Statement.output (s : Statement F G k) (v : Fin k → F) : G := polynomialValue s.z v • s.op

theorem weighted_sum_eq_polynomial (s : Statement F G k) (v : Fin k → F) :
    (∑ i, v i • s.bases i) = s.output v := by
  simp [Statement.bases, Statement.output, polynomialValue, Finset.sum_smul, smul_smul]

def Statement.target (s : Statement F G k) : First G k := (s.commits, s.nym)

def Statement.valid (s : Statement F G k) : Prop :=
  1 ≤ k ∧ k ≤ 64 ∧ s.op ≠ 0 ∧ s.bp1 ≠ 0 ∧ s.nym ≠ 0 ∧ s.nym ≠ s.bp1

def representation (pg : PedGens G) (s : Statement F G k) : Openings F k →ₗ[F] First G k where
  toFun w := (fun i => (w i).1 • pg.Y0 + (w i).2 • pg.Y1, ∑ i, (w i).1 • s.bases i)
  map_add' x y := by
    apply Prod.ext
    · funext i
      change ((x i).1 + (y i).1) • pg.Y0 + ((x i).2 + (y i).2) • pg.Y1 = _
      simp [add_smul, add_left_comm, add_assoc]
    · change ∑ i, ((x i).1 + (y i).1) • s.bases i = _
      simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    apply Prod.ext
    · funext i
      change (c * (w i).1) • pg.Y0 + (c * (w i).2) • pg.Y1 = _
      simp [smul_add, smul_smul]
    · change ∑ i, (c * (w i).1) • s.bases i = c • ∑ i, (w i).1 • s.bases i
      simp [Finset.smul_sum, smul_smul]

def ValidWitness (pg : PedGens G) (s : Statement F G k) (w : Openings F k) : Prop :=
  s.valid ∧ (∀ i, (w i).1 ≠ 0) ∧ representation pg s w = s.target

/-- The bijective shift of uniform masks used by the Schnorr response at a fixed challenge. -/
def responseShift (c : F) (w : Openings F k) : Openings F k ≃ Openings F k :=
  Equiv.addRight (c • w)

noncomputable def fs (pg : PedGens G) : CompactFS (Statement F G k) (Proof F k) (First G k) F where
  checks s π := by
    classical exact decide (s.valid ∧ (representation pg s π.2 - π.1 • s.target).2 ≠ 0)
  firstMsg s π := representation pg s π.2 - π.1 • s.target
  chal _ π := π.1

theorem recompute_honest (pg : PedGens G) (s : Statement F G k) (w a : Openings F k)
    (hw : ValidWitness pg s w) (c : F) :
    (fs pg).firstMsg s (c, responseShift c w a) = representation pg s a := by
  change representation pg s (a + c • w) - c • s.target = _
  rw [map_add, map_smul, hw.2.2, add_sub_cancel_right]

def meaning : Meaning F G (Statement F G k) where
  commits s := List.ofFn s.commits
  iss _ ms := ms.length = k ∧ ∀ x ∈ ms, x ≠ 0
  Wit := Openings F k
  rel s ops w := ops = List.ofFn w ∧ s.output (fun i => (w i).1) = s.nym
  Brk := Empty
  breaks _ b := b.elim

def extract (p q : Proof F k) : Openings F k :=
  (p.1 - q.1)⁻¹ • (p.2 - q.2)

def extractor (_ : Statement F G k) (p q : Proof F k) : (meaning (F := F) (G := G) (k := k)).Result :=
  .inl (List.ofFn (extract p q), extract p q)

theorem extracted_image (pg : PedGens G) (s : Statement F G k) (p q : Proof F k)
    (hfirst : (fs pg).firstMsg s p = (fs pg).firstMsg s q) (hc : p.1 ≠ q.1) :
    representation pg s (extract p q) = s.target := by
  change representation pg s p.2 - p.1 • s.target =
    representation pg s q.2 - q.1 • s.target at hfirst
  have hd : representation pg s p.2 - representation pg s q.2 = (p.1 - q.1) • s.target := by
    rw [sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by
      have hh := sub_eq_sub_iff_add_eq_add.mp hfirst
      simpa only [add_comm, add_left_comm, add_assoc] using hh)
  rw [extract, map_smul, map_sub, hd, ← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hc), one_smul]

theorem pairSound [DecidableEq F] (pg : PedGens G) :
    PairSound (fs pg) (slot1 (id : F → F) 1) meaning pg (extractor (k := k)) := by
  intro s p q h
  have img := extracted_image pg s p q h.1.2.2.1 h.1.2.2.2
  refine ⟨?_, fun _ => ⟨rfl, (weighted_sum_eq_polynomial s _).symm.trans (congrArg Prod.snd img)⟩⟩
  change List.Forall₂ (Opens pg) (List.ofFn s.commits) (List.ofFn (extract p q))
  apply List.forall₂_of_length_eq_of_get
  · simp
  · intro j hj hj'
    have i : j < k := by simpa using hj
    have hc := congrFun (congrArg Prod.fst img) ⟨j, i⟩
    simpa [Opens, representation, Statement.target] using hc.symm

end Pseudonym
