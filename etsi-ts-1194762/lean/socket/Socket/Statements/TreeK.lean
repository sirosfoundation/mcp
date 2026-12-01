-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.UnforgeTree

/-!
# T0.11 The cost of tree extraction with compatibility (`K′`): statements

The cost conjunct of (XT) and (U_T), `1 + (q + M)·ℓ·Σ_t (K_t − 1)`, is mis-specified for trees
with two or more rounds with `ell ≥ 2`. A node of the extractor collects `(k_r − 1)·ell_r` good
children before it selects `k_r − 1` compatible ones, so the cost grows with
`K′ = Π_r ((k_r − 1)·ell_r + 1)`, not with `ℓ·(K − 1)`.

- `treeSizeK'`: `K′` of a tree slot; `LayoutProof.sizeK'`: `K′` of one proof of a layout
  (`ell + 1` for a pair proof). With `ell_r = 1` for every round, `K′ = K`.
- **(XT′) `treeExtractionStatementK'`**: (XT) verbatim (hypotheses, extractor, success), with the
  cost `1 + (q + M)·Σ_t (K′_t − 1)`.
- **(U_T′) `unforgeTreeStatementK'`**: (U_T) verbatim, with the extractor's cost of (XT′).

They supersede (XT) and (U_T), which stay unchanged.

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

/-- `K′ = Π_r ((k_r − 1)·ell_r + 1)` of a tree slot. -/
def treeSizeK' {μ : ℕ} {Chal : Type} (ts : TreeSlot μ Chal) : ℕ :=
  ∏ r, ((ts.arity r - 1) * (ts.round r).ell + 1)

section xt

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}

/-- `K′` of one proof of a layout: `ell + 1` for a pair proof, `treeSizeK'` for a tree proof. -/
def LayoutProof.sizeK' {Chal Out : Type} : LayoutProof M Chal Out → ℕ
  | .pair _ κ => κ.ell + 1
  | .tree _ _ ts _ _ _ _ _ _ => treeSizeK' ts

variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **(XT′) The joint extraction with transcript trees**, with the cost in `K′` (supersedes
(XT)). For every `q` there is one black-box rerun algorithm `E`, fixed before the prover, such
that for every prover with at most `q` hash queries, under the fixed-tape reset policy:
- `ε − (q + M)·Σ_t κ_t ≤ Pr[E returns o and witnesses with ok o and every proof's witnesses
  right]`;
- expected complete runs at most `1 + (q + M)·Σ_t (K′_t − 1)`. -/
def treeExtractionStatementK' {n : ℕ} (S : StarSetting M Stmt Proof Commit H Chal Out)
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
        1 + (q + M) * ∑ t, ((Lay.proof t).sizeK' - 1 : ℝ≥0∞)

end xt

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

/-- **(U_T′) Unforgeability with tree plugins**, with the extractor's cost of (XT′) (supersedes
(U_T); see `Socket/Statements/UnforgeTree.lean`). -/
def unforgeTreeStatementK' [Fintype Nonce] [DecidableEq Msg] [Inhabited Msg] [DecidableEq F]
    (X : LayoutSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin M) → Stmt i → Nonce → Prop) (ν : Fin M → ℕ)
    (disclosed : Out → List (Fin L × Msg)) (ℓ : ℕ) : Prop :=
  (∀ t, (X.layout.proof t).Consistent S) → (∀ t, (X.layout.proof t).Bounded ℓ) →
  X.CoreSound → X.PlugSound → X.Wired →
  DisclosedOKT X enc disclosed → DomOKT X → IssLinkT X enc issOK → NonceBoundT binds ν →
  ∀ q₂ : ℕ, ∃ E : LayoutExtractor X q₂,
    (∀ Pv : OracleComp (ProverSpec H Chal) Out, IsQueryBoundP Pv (· matches .inr _) q₂ →
      expRuns (Rewinding.fixedTape.attempt (posRun S Pv q₂) E) ≤
        1 + (q₂ + M) * ∑ t, ((X.layout.proof t).sizeK' - 1 : ℝ≥0∞)) ∧
    ∀ (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₁ : ℕ),
      (∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) →
      (∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) →
      adv (unforgeExpT X enc issOK binds disclosed A) ≤
        (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (q₂ + M) * ∑ t, (X.layout.proof t).kappa (Fintype.card Chal) +
        adv (forgeExp I X.sg (rForgeT X enc issOK A E)) +
        adv (keyExp I (rKeyT X enc issOK A E)) +
        adv (relExp (allGens X.sg X.pg) (rRelT X enc issOK A E)) +
        adv (collExp enc (rCollT X enc issOK disclosed A E)) +
        ∑ p, adv (brkExpT X p (rBrkT X enc issOK A E p))

end Socket
