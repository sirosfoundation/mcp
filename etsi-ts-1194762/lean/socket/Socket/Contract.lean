-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Group
import Star.Setting
import Mathlib.Data.Fintype.Card

/-!
# S0.2 The plugin contract: meaning, and the two pair slots

A plugin brings its properties as hypotheses (PLAN.md v2 §2); this file gives their shapes for
soundness. The prover-side shapes (abort semantics, completeness, privacy) are in
`Socket/Prover.lean`, the tree slot in `Socket/Slot/Tree.lean`.

**Meaning** (`Meaning`): what a plugin's extractor gives for a statement `s`.
- `commits s`: the commitments `D_j` of its view, in index order (A.7.1.9).
- `iss s ms`: the **issuance predicate** on the committed messages, what the issuer's attribute
  handler guarantees (A.7.1.4), for example device binding's limb bound `m_j < 2^b_x`. The relation
  is only claimed for messages that satisfy it.
- `Wit`, `rel s ops w`: the plugin's own witness and its relation over the openings `ops`.
- `Brk`, `breaks s b`: the plugin's stated failure events, for example an explicit Pedersen
  relation (RP-4's alternative).
`Meaning.Holds pg s r`: the extraction result `r` is openings of every commitment with a witness
(valid when `iss` holds), or a stated failure event.

**The pair slots.** A pair-slot proof is Theorem A's compact Fiat–Shamir form (`Star.CompactFS`)
whose challenge is the answer of one hash query, of the answer type `Chal` common to all proofs.
`PairSlot` adds:
- `compat c c'`: two transcripts with the same first message and the challenges `c`, `c'` give a
  witness;
- `ell`: at most `ell` answers are incompatible with any given answer (itself included).

Slot 1 (`slot1`): the answers differ in the proof's view (`view : Chal → V`, for example the
scalar of `hash_to_scalar`); `ell` is the size of the largest fibre of the view. Slot 2
(`Socket/Slot/Derived.lean`): compatibility of the derived sub-challenges.

`PairSound`: 2-special soundness with compatibility, a plugin hypothesis.

Definitions only; no proofs.
-/

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- **The extraction meaning of one proof** (see the module docstring). -/
structure Meaning (F G Stmt : Type) where
  /-- The commitments of the statement's view, in index order. -/
  commits : Stmt → List G
  /-- The issuance predicate on the committed messages. -/
  iss : Stmt → List F → Prop
  /-- The plugin's own witness. -/
  Wit : Type
  /-- The relation over the openings and the own witness. -/
  rel : Stmt → List (F × F) → Wit → Prop
  /-- The plugin's stated failure events. -/
  Brk : Type
  /-- `b` is a valid failure event for `s`. -/
  breaks : Stmt → Brk → Prop

/-- An extraction result: openings with a witness, or a failure event. -/
abbrev Meaning.Result {Stmt : Type} (M : Meaning F G Stmt) : Type :=
  (List (F × F) × M.Wit) ⊕ M.Brk

/-- The extraction result `r` holds for `s`: the openings open every commitment of the view and,
when the opened messages satisfy the issuance predicate, the relation holds; or `r` is a stated
failure event. -/
def Meaning.Holds {Stmt : Type} (M : Meaning F G Stmt) (pg : PedGens G) (s : Stmt) :
    M.Result → Prop
  | .inl (ops, w) =>
      List.Forall₂ (Opens pg) (M.commits s) ops ∧ (M.iss s (ops.map Prod.fst) → M.rel s ops w)
  | .inr b => M.breaks s b

/-- **A pair slot** (slots 1 and 2): the compatibility of two challenges and the bound on
incompatible challenges per centre. -/
structure PairSlot (Chal : Type) where
  /-- Two transcripts with these challenges (and one first message) give a witness. -/
  compat : Chal → Chal → Bool
  /-- At most `ell` challenges are incompatible with any centre, the centre included. -/
  ell : ℕ

/-- The bound of a pair slot: every answer is incompatible with itself, and at most `ell`
answers are incompatible with any centre (itself included); a property of the slot, checked once
per plugin. -/
def PairSlot.Bound {Chal : Type} [Fintype Chal] (κ : PairSlot Chal) : Prop :=
  ∀ c : Chal, κ.compat c c = false ∧
    (Finset.univ.filter fun x => κ.compat c x = false).card ≤ κ.ell

/-- Slot 1: two answers are compatible when their views differ (the view of a scalar challenge
is the scalar itself); `ell` bounds the fibres of the view. -/
def slot1 {Chal V : Type} [DecidableEq V] (view : Chal → V) (ell : ℕ) : PairSlot Chal where
  compat c c' := decide (view c ≠ view c')
  ell := ell

/-- A transcript pair whose challenges are compatible: Theorem A's `TranscriptPair` (both pass
every check but the challenge equation, same first message, different challenges) and
`compat`. -/
def CompatPair {Stmt Proof Commit Chal : Type} (fs : CompactFS Stmt Proof Commit Chal)
    (κ : PairSlot Chal) (s : Stmt) (π₁ π₂ : Proof) : Prop :=
  fs.TranscriptPair s π₁ π₂ ∧ κ.compat (fs.chal s π₁) (fs.chal s π₂) = true

/-- **2-special soundness with compatibility** (slots 1 and 2), a plugin hypothesis: a
compatible transcript pair gives, through `ext`, a result that holds. -/
def PairSound {Stmt Proof Commit Chal : Type} (fs : CompactFS Stmt Proof Commit Chal)
    (κ : PairSlot Chal) (M : Meaning F G Stmt) (pg : PedGens G)
    (ext : Stmt → Proof → Proof → M.Result) : Prop :=
  ∀ s π₁ π₂, CompatPair fs κ s π₁ π₂ → M.Holds pg s (ext s π₁ π₂)

end Socket
