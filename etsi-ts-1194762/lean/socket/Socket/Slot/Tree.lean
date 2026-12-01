-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Contract
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# S0.5 Slot 3: transcript trees (multi-round proofs)

A slot-3 plugin (example: Bulletproofs) has `μ` rounds; round `r`'s challenge is the answer of its
own hash query on the transcript so far. Its compact form `TreeFS`:
- `checks s π`: every check except the `μ` challenge equations;
- `pre r s π`: the transcript up to and including round `r`'s prover message, as the verifier
  recomputes it (the prover messages of rounds `≤ r` and the challenges of rounds `< r`); it is
  the input of round `r`'s hash query, together with the statement;
- `chal r s π`: round `r`'s challenge as the proof carries it.

Round `r` is a compact proof system on its own (`TreeFS.round r`, a `Star.CompactFS` whose
"first message" is `pre r`), so each round is one entry of Theorem A's star setting, and the
positional run of `lean/star` answers it unchanged.

**Tree special soundness** (`TreeSound`), a plugin hypothesis. A `TreeSlot` gives the arities
`k_r` and, per round, a compatibility relation with its bound `ell_r` (as `PairSlot`). A
transcript tree (`TranscriptTree`) is a family of proofs indexed by paths
`p : (r : Fin μ) → Fin (k r)` such that every proof passes `checks`, two proofs whose paths agree
below round `r` have the same transcript up to round `r`, two proofs whose paths agree through
round `r` have the same round-`r` challenge (edge coherence: the challenge labels the edge), and
two proofs whose paths agree below round `r` and differ at round `r` have compatible round-`r`
challenges. This is the tree of Attema, Fehr and Klooß (edges labelled with challenges, pairwise
compatible siblings). A tree gives a result that holds (`Meaning.Holds`, `Socket/Contract.lean`).

`treeKappa`: the knowledge error of the interactive protocol,
`1 − Π_r (1 − (k_r − 1)·ell_r / N)`; `treeSize`: `K = Π_r k_r`. Both enter the slot-3
statement (`Socket/Statements/S2Tree.lean`).

Definitions only; no proofs.
-/

open ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- **A slot-3 proof in compact form** (see the module docstring). -/
structure TreeFS (μ : ℕ) (Stmt Proof Chal : Type) (Pre : Fin μ → Type) where
  /-- Every check except the `μ` challenge equations. -/
  checks : Stmt → Proof → Bool
  /-- The transcript up to round `r`'s prover message, recomputed. -/
  pre : (r : Fin μ) → Stmt → Proof → Pre r
  /-- Round `r`'s challenge, as the proof carries it. -/
  chal : Fin μ → Stmt → Proof → Chal

/-- Round `r` as a compact proof system: its "first message" is the transcript so far. -/
def TreeFS.round {μ : ℕ} {Stmt Proof Chal : Type} {Pre : Fin μ → Type}
    (tf : TreeFS μ Stmt Proof Chal Pre) (r : Fin μ) : CompactFS Stmt Proof (Pre r) Chal where
  checks := tf.checks
  firstMsg := tf.pre r
  chal := tf.chal r

/-- **Slot 3**: the arities and, per round, the compatibility of challenges and its bound. -/
structure TreeSlot (μ : ℕ) (Chal : Type) where
  /-- `k_r`, the number of children at round `r`. -/
  arity : Fin μ → ℕ
  /-- Round `r`'s pair slot: compatibility of sibling challenges and its bound. -/
  round : Fin μ → PairSlot Chal

/-- **A transcript tree** for statement `s`: proofs indexed by paths, sharing their transcript up
to round `r` when their paths agree below `r`, sharing their round-`r` challenge when their paths
agree through `r`, with compatible round-`r` challenges when their paths agree below `r` and
differ at `r`. -/
def TranscriptTree {μ : ℕ} {Stmt Proof Chal : Type} {Pre : Fin μ → Type}
    (tf : TreeFS μ Stmt Proof Chal Pre) (ts : TreeSlot μ Chal) (s : Stmt)
    (t : ((r : Fin μ) → Fin (ts.arity r)) → Proof) : Prop :=
  (∀ p, tf.checks s (t p) = true) ∧
  (∀ p p' (r : Fin μ), (∀ r' < r, p r' = p' r') → tf.pre r s (t p) = tf.pre r s (t p')) ∧
  (∀ p p' (r : Fin μ), (∀ r' ≤ r, p r' = p' r') → tf.chal r s (t p) = tf.chal r s (t p')) ∧
  (∀ p p' (r : Fin μ), (∀ r' < r, p r' = p' r') → p r ≠ p' r →
    (ts.round r).compat (tf.chal r s (t p)) (tf.chal r s (t p')) = true)

/-- **Tree special soundness**, a plugin hypothesis: a transcript tree gives, through `ext`, a
result that holds. -/
def TreeSound {μ : ℕ} {Stmt Proof Chal : Type} {Pre : Fin μ → Type}
    (tf : TreeFS μ Stmt Proof Chal Pre) (ts : TreeSlot μ Chal) (M : Meaning F G Stmt)
    (pg : PedGens G) (ext : Stmt → (((r : Fin μ) → Fin (ts.arity r)) → Proof) → M.Result) :
    Prop :=
  ∀ s t, TranscriptTree tf ts s t → M.Holds pg s (ext s t)

/-- The knowledge error of the interactive protocol: `1 − Π_r (1 − (k_r − 1)·ell_r / N)`. -/
noncomputable def treeKappa {μ : ℕ} {Chal : Type} (ts : TreeSlot μ Chal) (N : ℕ) : ℝ≥0∞ :=
  1 - ∏ r, (1 - ((ts.arity r - 1) * (ts.round r).ell : ℝ≥0∞) / N)

/-- The number of leaves, `K = Π_r k_r`. -/
def treeSize {μ : ℕ} {Chal : Type} (ts : TreeSlot μ Chal) : ℕ :=
  ∏ r, ts.arity r

end Socket
