-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.S2Pair
import Socket.Slot.Tree

/-!
# S0.11 S2 for the tree slot (slot 3): statements

**Layout.** The proofs of a presentation are entries of Theorem A's star setting
`S : StarSetting M …`, one entry per hash query: a pair-slot proof is one entry, a slot-3 proof
with `μ` rounds is `μ` entries (`TreeFS.round`, `Socket/Slot/Tree.lean`). `TreeLayout` gives the
`n` proofs: proof `t` is either `.pair i` (entry `i`, with its pair slot) or `.tree μ rnd ts`
(rounds at entries `rnd r`, with the arities and per-round compatibilities `ts`).

**The extractor.** (XT) states the extractor **black-box**: a rerun algorithm `E` over
Theorem A's positional reruns, fixed before the prover (`∃ E, ∀ P`), run under the fixed-tape
reset policy. (XT) is superseded by (XT′) (`Socket/Statements/TreeK.lean`), which names the
extractor (`treeExtractor`, `Socket/TreeExtractor.lean`: a star of transcript trees, in the
manner of Attema, Fehr and Klooß's multi-round Fiat–Shamir extractor) and corrects the cost.

**(XT) `treeExtractionStatement`**, for a layout with `M` entries, a prover with at most `q` hash
queries and `N = |Chal|`:
- `ε − (q + M)·Σ_t κ_t ≤ Pr[E returns o with ok o, a compatible pair for every pair proof and a
  transcript tree for every tree proof]`, with `κ_t = ℓ_t / N` for a pair proof and
  `treeKappa ts N` for a tree proof;
- expected complete runs at most `1 + (q + M)·Σ_t (K_t − 1)·ℓ_max`, with `K_t = treeSize ts`
  (`K = 2` for a pair).
For a layout of pairs only, this is the bound of (X′) with `Σ_t κ_t ≤ m·ℓ/N`.

A tree proof carries its own statement and proof types `A`, `Q` with accessors `stmtOf`,
`proofOf` from the output; `LayoutProof.Consistent` ties them to the star setting's round
entries (same checks and challenges, and each round entry's hash input determines the statement
and the transcript so far), so no type casts are needed. A tree's witnesses are the proofs at its
paths; one leaf is the output's own proof.

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}

/-- One proof of the layout: a pair-slot entry, or a tree proof whose `μ` rounds are entries.
For a tree proof, `stmtOf o` and `proofOf o` read its statement and its one proof from the
output, and `tf` is its compact multi-round form. -/
inductive LayoutProof (M : ℕ) (Chal Out : Type) where
  | pair (i : Fin M) (κ : PairSlot Chal)
  | tree (μ : ℕ) (rnd : Fin μ → Fin M) (ts : TreeSlot μ Chal) (A Q : Type) (Pre : Fin μ → Type)
      (tf : TreeFS μ A Q Chal Pre) (stmtOf : Out → A) (proofOf : Out → Q)

/-- A layout: `n` proofs over the `M` entries. -/
structure TreeLayout (M : ℕ) (Chal Out : Type) (n : ℕ) where
  proof : Fin n → LayoutProof M Chal Out

/-- The knowledge error of one proof of the layout. -/
noncomputable def LayoutProof.kappa {Chal Out : Type} (N : ℕ) : LayoutProof M Chal Out → ℝ≥0∞
  | .pair _ κ => (κ.ell : ℝ≥0∞) / N
  | .tree _ _ ts _ _ _ _ _ _ => treeKappa ts N

/-- The tree size of one proof (`2` for a pair). -/
def LayoutProof.size {Chal Out : Type} : LayoutProof M Chal Out → ℕ
  | .pair _ _ => 2
  | .tree _ _ ts _ _ _ _ _ _ => treeSize ts

/-- The extraction witnesses of one proof for output `o`: a second proof (pair), or a transcript
tree (tree). -/
def LayoutProof.Wit {Chal Out : Type} (_S : StarSetting M Stmt Proof Commit H Chal Out) :
    LayoutProof M Chal Out → Type
  | .pair i _ => Proof i
  | .tree _ _ ts _ Q _ _ _ _ => ((r : Fin _) → Fin (ts.arity r)) → Q

/-- The witnesses of one proof are right for `o`: a compatible pair, or a transcript tree one of
whose leaves is `o`'s own proof. -/
def LayoutProof.Good {Chal Out : Type} (S : StarSetting M Stmt Proof Commit H Chal Out)
    (o : Out) : (lp : LayoutProof M Chal Out) → lp.Wit S → Prop
  | .pair i κ, π₂ => CompatPair (S.fs i) κ (S.stmt i o) (S.proof i o) π₂
  | .tree _ _ ts _ _ _ tf stmtOf proofOf, t =>
      TranscriptTree tf ts (stmtOf o) t ∧ ∃ p, t p = proofOf o

/-- The bounds of one proof: every slot bounded by `ℓ`, every arity at least `1`, every round's
compatibility of a tree proof symmetric (a transcript tree needs sibling challenges compatible in
both orders), and every tree proof has at least one round (a zero-round proof has no entry, so
acceptance says nothing about it). -/
def LayoutProof.Bounded {Chal Out : Type} [Fintype Chal] (ℓ : ℕ) :
    LayoutProof M Chal Out → Prop
  | .pair _ κ => κ.Bound ∧ κ.ell ≤ ℓ
  | .tree μ _ ts _ _ _ _ _ _ => 1 ≤ μ ∧ ∀ r, 1 ≤ ts.arity r ∧ (ts.round r).Bound ∧
      (ts.round r).ell ≤ ℓ ∧ ∀ c c', (ts.round r).compat c c' = (ts.round r).compat c' c

/-- A tree proof is consistent with the star setting: its round `r` is entry `rnd r`, with the
same checks and challenge, and entry `rnd r`'s hash input determines the statement, the
transcripts up to rounds `r' ≤ r` and the challenges of rounds `r' < r` (the per-round injective
encoding of the transcript so far). -/
def LayoutProof.Consistent {Chal Out : Type} (S : StarSetting M Stmt Proof Commit H Chal Out) :
    LayoutProof M Chal Out → Prop
  | .pair _ _ => True
  | .tree _ rnd _ _ _ _ tf stmtOf proofOf => ∀ r o,
      (S.fs (rnd r)).checks (S.stmt (rnd r) o) (S.proof (rnd r) o) =
        tf.checks (stmtOf o) (proofOf o) ∧
      (S.fs (rnd r)).chal (S.stmt (rnd r) o) (S.proof (rnd r) o) =
        tf.chal r (stmtOf o) (proofOf o) ∧
      ∀ o', S.hashOf (rnd r) o = S.hashOf (rnd r) o' → stmtOf o = stmtOf o' ∧
        ∀ r' ≤ r, tf.pre r' (stmtOf o) (proofOf o) = tf.pre r' (stmtOf o') (proofOf o') ∧
          (r' < r → tf.chal r' (stmtOf o) (proofOf o) = tf.chal r' (stmtOf o') (proofOf o'))

variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **(XT) The joint extraction with transcript trees**. For every `q`
there is one black-box rerun algorithm `E`, fixed before the prover, such that for every prover
with at most `q` hash queries, under the fixed-tape reset policy:
- `ε − (q + M)·Σ_t κ_t ≤ Pr[E returns o and witnesses with ok o and every proof's witnesses
  right]`;
- expected complete runs at most `1 + (q + M)·ℓ·Σ_t (K_t − 1)`.

Superseded: the cost conjunct is mis-specified for trees with two or more rounds with ell ≥ 2; see treeExtractionStatementK' / unforgeTreeStatementK'. -/
def treeExtractionStatement {n : ℕ} (S : StarSetting M Stmt Proof Commit H Chal Out)
    (Lay : TreeLayout M Chal Out n) (ℓ : ℕ) : Prop :=
  (∀ t, (Lay.proof t).Consistent S) → (∀ t, (Lay.proof t).Bounded ℓ) →
  ∀ q : ℕ, ∃ E : OracleComp (unifSpec + Rewinding.rerunSpec (Fin (q + M) → Chal) (RunOut M q Out))
      (Option (Out × ((t : Fin n) → (Lay.proof t).Wit S))),
    ∀ (Pv : OracleComp (ProverSpec H Chal) Out), IsQueryBoundP Pv (· matches .inr _) q →
      letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
        UniformAnswerMeasure.ofFiniteNonempty _
      (Pr{let b ← starVerifyRun S Pv}[b = true] -
          (q + M) * ∑ t, (Lay.proof t).kappa (Fintype.card Chal) ≤
        Pr{let r ← Rewinding.fixedTape.attempt (posRun S Pv q) E}[∃ o ws, r.1 = some (o, ws) ∧
          S.ok o = true ∧ ∀ t, (Lay.proof t).Good S o (ws t)]) ∧
      expRuns (Rewinding.fixedTape.attempt (posRun S Pv q) E) ≤
        1 + (q + M) * ℓ * ∑ t, ((Lay.proof t).size - 1 : ℝ≥0∞)

end Socket
