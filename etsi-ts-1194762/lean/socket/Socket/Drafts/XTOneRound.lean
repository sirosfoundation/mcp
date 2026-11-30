-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.S2Tree

/-!
# Draft, option (c) for (XT): one-round trees (not frozen; not a top theorem)

**(XT₁) `treeExtractionOneRoundStatement`**: (XT) for layouts whose tree proofs have **one round**
(`OneRound`: `μ ≤ 1`, a `k`-special-sound one-round plugin); round compatibility is symmetric by
`LayoutProof.Bounded` (correction b44c830). The bound and the cost are those of (XT), verbatim: at `μ = 1`, `κ_t = (k_t − 1)·ell_t/N` and
`K_t = k_t`, so the loss is `(q + M)·Σ_t (k_t − 1)·ell_t/N` and the cost
`1 + (q + M)·ℓ·Σ_t (k_t − 1)`.

**What it loses against (XT)**: multi-round tree plugins (`μ ≥ 2`, for example Bulletproofs with
`log₂ n` rounds) are excluded. Nothing else changes: same extractor form (black-box, fixed before
the prover), same loss and cost form, no in-order or bounded-query restriction.

**S2_T and U_T on top of it**: unchanged in form, with the extra hypothesis
`∀ t, (X.layout.proof t).OneRound` (the core and the pair plugins satisfy it trivially).

**Proof route** (estimate 20–30 h): the M1 table lemma (T′) generalised from one compatible
sibling to `k − 1` pairwise compatible siblings at the proof's position. The column argument: with
symmetric compatibility, a column with more than `(k − 1)·ell` good values holds `k` pairwise
compatible ones (greedily); the expected draws for `k − 1` siblings are at most `(k − 1)·ell` per
position. The M1 eager-table bridge and the shape lemma carry over.

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}

/-- A tree proof has at most one round (a pair proof: always). -/
def LayoutProof.OneRound : LayoutProof M Chal Out → Prop
  | .pair _ _ => True
  | .tree μ _ _ _ _ _ _ _ _ => μ ≤ 1

variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **(XT₁) Tree extraction for one-round trees** (draft, option (c)). -/
def treeExtractionOneRoundStatement {n : ℕ} (S : StarSetting M Stmt Proof Commit H Chal Out)
    (Lay : TreeLayout M Chal Out n) (ℓ : ℕ) : Prop :=
  (∀ t, (Lay.proof t).OneRound) → treeExtractionStatement S Lay ℓ

end Socket
