-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PSRepresentation
import Mathlib.Algebra.Field.ZMod

/-!
An algebraic feasibility test for a proposed extension of the keyed BBS#
validity proof. The public statement retains one hidden attribute, its one
Pedersen commitment, the blinded holder point and the issuer's randomized
points. The challenge must be computed from the public statement and all
three first messages in a separately specified protocol.

The new commitment check shares the validity proof's attribute response.
It is a proposed extension of Figure 8 of ePrint 2025/619. No hash encoding,
holder proof, issuance game, or public issuer verification is defined here.
-/

namespace Socket.Credential.BbsSharp

open scoped BigOperators
open Star

variable {F G Nonce : Type} [Field F] [AddCommGroup G] [Module F G]

structure Statement (F G Nonce : Type) where
  issuerPublic : G
  nonce : Nonce
  A : G
  B : G
  D : G
  holderBlind : G
  C : G
  g : G
  g0 : G
  g1 : G
  pg : PedGens G

/-- Figure 8's validity responses and the extra commitment blinding response.
The coordinate order is e, r1, r3, m, r, rho. -/
structure Proof (F : Type) where
  challenge : F
  response : Fin 6 → F

variable (s : Statement F G Nonce)

/-- One column per response, in the two validity equations and the new
Pedersen equation. The shared message response occurs in both equations. -/
def column : Fin 6 → G × G × G
  | 0 => (s.A, 0, 0)
  | 1 => (s.D, 0, 0)
  | 2 => (0, s.D, 0)
  | 3 => (0, s.g1, s.pg.Y0)
  | 4 => (0, s.g, 0)
  | 5 => (0, 0, s.pg.Y1)

def representation : (Fin 6 → F) →ₗ[F] (G × G × G) where
  toFun w := ∑ i, w i • column s i
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t a := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

def target : G × G × G := (s.B, s.g0 + s.holderBlind, -s.C)

def firstMessage (p : Proof F) : G × G × G :=
  representation s p.response - p.challenge • target s

def compact [DecidableEq G] (_s : Statement F G Nonce) :
    CompactFS (Statement F G Nonce) (Proof F)
    (G × G × G) F where
  checks s _ := decide (s.A ≠ 0 ∧ s.D ≠ 0)
  firstMsg s := firstMessage s
  chal _ p := p.challenge

def read (a b : Proof F) : Fin 6 → F :=
  (a.challenge - b.challenge)⁻¹ • (a.response - b.response)

/-- Figure 8 uses negative responses for e and the hidden message. -/
def issuerExponent (w : Fin 6 → F) : F := -w 0
def message (w : Fin 6 → F) : F := -w 3
def opening (w : Fin 6 → F) : F := -w 5
def holderPoint (w : Fin 6 → F) : G := s.holderBlind - w 4 • s.g
def recoveredCredential (w : Fin 6 → F) : G :=
  (w 2 / w 1) • s.A

def ValidOpening (w : Fin 6 → F) : Prop :=
  Opens s.pg s.C (message w, opening w)

def KeyedCredential (x : F) (w : Fin 6 → F) : Prop :=
  (x + issuerExponent w) • recoveredCredential s w =
    s.g0 + holderPoint s w + message w • s.g1

theorem represents (w : Fin 6 → F) :
    representation s w = target s ↔
      s.B = w 0 • s.A + w 1 • s.D ∧
      s.g0 + s.holderBlind = w 2 • s.D + w 3 • s.g1 + w 4 • s.g ∧
      -s.C = w 3 • s.pg.Y0 + w 5 • s.pg.Y1 := by
  simp [representation, target, column, Fin.sum_univ_succ, add_assoc, eq_comm]

theorem pair_represents [DecidableEq G] (a b : Proof F)
    (h : (compact s).TranscriptPair s a b) :
    representation s (read a b) = target s := by
  exact Socket.Credential.PS.reconstruct_pair (representation s) (target s)
    h.2.2.2 h.2.2.1

theorem extracted_opening [DecidableEq G] (a b : Proof F)
    (h : (compact s).TranscriptPair s a b) : ValidOpening s (read a b) := by
  have hr := (represents s (read a b)).mp (pair_represents s a b h)
  rcases hr with ⟨_, _, hc⟩
  unfold ValidOpening message opening Opens
  rw [← neg_neg s.C, hc]
  simp only [neg_smul]
  abel

theorem keyed_credential [DecidableEq G] (x : F) (a b : Proof F)
    (h : (compact s).TranscriptPair s a b)
    (issuer : s.B = x • s.A) (r1_nonzero : (read a b) 1 ≠ 0) :
    KeyedCredential s x (read a b) := by
  let w := read a b
  have hr := (represents s w).mp (pair_represents s a b h)
  obtain ⟨hfirst, hsecond, _⟩ := hr
  have factor : (x + issuerExponent w) • s.A = w 1 • s.D := by
    unfold issuerExponent
    rw [add_smul, neg_smul, ← issuer, hfirst]
    abel
  have ratio : (w 2 / w 1) * w 1 = w 2 := by
    rw [div_mul_cancel₀ _ r1_nonzero]
  have signed : (x + issuerExponent w) • recoveredCredential s w = w 2 • s.D := by
    unfold recoveredCredential
    rw [smul_comm, factor, smul_smul, ratio]
  unfold KeyedCredential
  rw [signed]
  unfold holderPoint message
  rw [neg_smul]
  change w 2 • s.D = s.g0 + (s.holderBlind - w 4 • s.g) + -(w 3 • s.g1)
  calc
    w 2 • s.D = (s.g0 + s.holderBlind) - w 3 • s.g1 - w 4 • s.g := by
      rw [hsecond]
      abel
    _ = _ := by abel

theorem credential_nonzero [DecidableEq G] (a b : Proof F)
    (h : (compact s).TranscriptPair s a b)
    (r1_nonzero : (read a b) 1 ≠ 0) (r3_nonzero : (read a b) 2 ≠ 0) :
    recoveredCredential s (read a b) ≠ 0 := by
  have a_nonzero : s.A ≠ 0 := (of_decide_eq_true h.1).1
  unfold recoveredCredential
  exact smul_ne_zero (div_ne_zero r3_nonzero r1_nonzero) a_nonzero

def honestProof (w mask : Fin 6 → F) (c : F) : Proof F :=
  ⟨c, mask + c • w⟩

theorem honest_first (w mask : Fin 6 → F) (c : F)
    (valid : representation s w = target s) :
    firstMessage s (honestProof w mask c) = representation s mask := by
  exact Socket.Credential.PS.reconstruct_honest (representation s) (target s)
    w valid mask c

theorem honest_pair [DecidableEq G] (w mask : Fin 6 → F) (c d : F)
    (valid : representation s w = target s) (nonzero : s.A ≠ 0 ∧ s.D ≠ 0)
    (different : c ≠ d) :
    (compact s).TranscriptPair s (honestProof w mask c) (honestProof w mask d) := by
  refine ⟨by simpa [compact] using nonzero, by simpa [compact] using nonzero, ?_, different⟩
  exact (honest_first s w mask c valid).trans (honest_first s w mask d valid).symm

section Example

abbrev F11 := ZMod 11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- A satisfiable instance with one hidden value, nonzero issuer factor and
distinct commitment generators. This is a feasibility fixture only. -/
def toy : Statement F11 F11 Nat where
  issuerPublic := 2
  nonce := 42
  A := 1
  B := 2
  D := 8
  holderBlind := 5
  C := 4
  g := 1
  g0 := 2
  g1 := 3
  pg := ⟨5, 4⟩

def toyWitness : Fin 6 → F11
  | 0 => 8
  | 1 => 2
  | 2 => 3
  | 3 => 7
  | 4 => 6
  | 5 => 4

def toyMask : Fin 6 → F11 := fun _ => 1

theorem example_valid : representation toy toyWitness = target toy := by decide

theorem example_pair :
    (compact toy).TranscriptPair toy (honestProof toyWitness toyMask 0)
      (honestProof toyWitness toyMask 1) := by
  exact honest_pair toy toyWitness toyMask 0 1 example_valid (by decide) (by decide)

theorem example_opening : ValidOpening toy
    (read (honestProof toyWitness toyMask 0) (honestProof toyWitness toyMask 1)) :=
  extracted_opening toy _ _ example_pair

theorem example_keyed : KeyedCredential toy 2
    (read (honestProof toyWitness toyMask 0) (honestProof toyWitness toyMask 1)) := by
  apply keyed_credential toy 2 _ _ example_pair (by decide)
  norm_num [read, honestProof, toyWitness, toyMask]
  decide

end Example

end Socket.Credential.BbsSharp
