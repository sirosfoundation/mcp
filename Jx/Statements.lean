-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.Extractor

/-!
# 0.5 Statements (drafts for approval)

STATUS: drafted 2026-11-29 (Phase 0); approved by the annex session on Peter's delegation,
2026-11-30, with changes (1)–(3) (README.md, "Approval"). Each statement is a `Prop`; it
type-checks, and nothing here proves it. The top theorems (`scripts/tops.txt`) will prove `jointExtractionStatement`,
`jointExtractorSoundStatement`, `forkBBoundStatement` and `forkBRBoundStatement`.

Notation: `q` bounds the prover's random-oracle queries; `qH = q + 1` is the fork budget and
`Q = q + 2 = qH + 1` the number of fork slots (the prover's queries and the two verifier queries);
`h = |Chal|`, `1/h = FiatShamir.challengeSpaceInv Chal`; `ε` is the joint acceptance probability
(`jointVerifyRun`). Probabilities are in `ℝ≥0∞`, where subtraction truncates at `0`. The
probabilities of the wrapped oracle `unifSpec + (Unit →ₒ Chal)` are taken with its challenge
oracle uniform (`IsUniformSpec.ofFintypeInhabited`, as in VCV-io's `replayForkingBound`).

How the main statement follows (composed variant): `liftBoundStatement` and
`advBoundStatement` (the live query log has at most `Q` entries); `acceptanceStatement` (`ε` is
the probability that `runJ` has a fork point) with `forkBAccBoundStatement` (VCV-io's
`replayForkingBound`) gives `forkBBoundStatement`; `forkBRBoundStatement` (VCV-io's
`le_probEvent_isSome_forkReplay`, with `forkBRReachableStatement`); `fbMonotoneStatement`; and
for the event, `forkBSoundStatement` and `forkBRSoundStatement`.
-/

open OracleComp OracleSpec

namespace Jx

/-- The loss of one replay fork with `Q` fork slots and challenge-space inverse `hInv`:
`x (x/Q − hInv)` (VCV-io's `replayForkingBound`; truncated subtraction in `ℝ≥0∞`). -/
noncomputable def fb (Q hInv x : ENNReal) : ENNReal := x * (x / Q - hInv)

/-- `fb Q hInv` is monotone. -/
def fbMonotoneStatement : Prop := ∀ Q hInv : ENNReal, Monotone (fb Q hInv)

/-- **Lift bound.** Renaming the oracle (`liftProver`) preserves the bound on random-oracle
queries. -/
def liftBoundStatement : Prop :=
  ∀ {StmtB CommitB StmtR CommitR Chal Out : Type}
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    FiatShamir.nmaHashQueryBound (M := Unit) (Commit := HashIn StmtB CommitB StmtR CommitR)
      (Chal := Chal) (liftProver P) q

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

section joint

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Inhabited Out] [Inhabited Chal] [SampleableType Chal] [Fintype Chal]

/-- **Adversary bound.** The adversary `jointAdv` makes at most `q + 2` random-oracle queries:
the prover's and the two verifier queries. -/
def advBoundStatement (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  ∀ (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    FiatShamir.nmaHashQueryBound (M := Unit) (Commit := HashIn StmtB CommitB StmtR CommitR)
      (Chal := Chal) ((jointAdv S P).main ()) (q + 2)

/-- **Acceptance.** For a prover with at most `q` queries, the probability that the wrapped run
has a fork point within `q + 2` slots is the joint acceptance probability `ε`. -/
def acceptanceStatement (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  ∀ (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
    Pr[fun x => (jForkPoint (q + 1) x).isSome | runJ S P] = Pr[= true | jointVerifyRun S P]

/-- **First fork, bound in the fork-point probability** (any budget `qH`). -/
def forkBAccBoundStatement (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    Prop :=
  ∀ (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (qH : ℕ),
    letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
    fb ((qH : ENNReal) + 1) (FiatShamir.challengeSpaceInv Chal)
        Pr[fun x => (jForkPoint qH x).isSome | runJ S P] ≤
      Pr[fun r => r.isSome | forkB S P qH]

/-- **First fork, bound in `ε`** (top: `Jx.forkB_bound`): `fb Q (1/h) ε ≤ Pr[forkB succeeds]`. -/
def forkBBoundStatement (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  ∀ (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
    fb ((q : ENNReal) + 2) (FiatShamir.challengeSpaceInv Chal) Pr[= true | jointVerifyRun S P] ≤
      Pr[fun r => r.isSome | forkB S P (q + 1)]

/-- **First fork, soundness.** A success of `forkB` gives two traces whose outputs `o₁`, `o₂`
have the same `B` statement and form a `B` transcript pair `(proofB o₁, proofB o₂)` for it; and
`o₁` passes the rest of the acceptance (`ok`). -/
def forkBSoundStatement (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  ∀ (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (qH : ℕ)
    (x₁ x₂ : JTrace StmtB CommitB StmtR CommitR Chal Out),
    some (x₁, x₂) ∈ support (forkB S P qH) →
      S.ok x₁.forgery.2.2.1 = true ∧
      S.stmtB x₂.forgery.2.2.1 = S.stmtB x₁.forgery.2.2.1 ∧
      S.fsB.TranscriptPair (S.stmtB x₁.forgery.2.2.1)
        (S.proofB x₁.forgery.2.2.1) (S.proofB x₂.forgery.2.2.1)

/-- **Second fork, reachability.** Every index `rIndex` selects is the index of a challenge query
in `forkB`'s logged run (VCV-io's `CfReachable`), so the replay forking lemma applies. -/
def forkBRReachableStatement (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    Prop :=
  ∀ (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (qH : ℕ),
    CfReachable (forkB S P qH) (qb qH) (Sum.inr ()) (rIndex S qH)

/-- **Second fork, bound** (top: `Jx.forkBR_bound`): for a prover with at most `q` queries,
`fb Q (1/h) Pr[forkB succeeds] ≤ Pr[forkBR succeeds]`. -/
def forkBRBoundStatement (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    Prop :=
  ∀ (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
    fb ((q : ENNReal) + 2) (FiatShamir.challengeSpaceInv Chal)
        Pr[fun r => r.isSome | forkB S P (q + 1)] ≤
      Pr[fun r => r.isSome | forkBR S P (q + 1)]

/-- **Second fork, soundness.** A success of `forkBR` consists of two successful first forks
`(x₁, x₂)` and `(y₁, y₂)`; the outputs `o` of `x₁` and `o'` of `y₁` have the same `R` statement
and form an `R` transcript pair `(proofR o, proofR o')` for it. -/
def forkBRSoundStatement (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  ∀ (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (qH : ℕ)
    (r₁ r₂ : Option (JTrace StmtB CommitB StmtR CommitR Chal Out ×
      JTrace StmtB CommitB StmtR CommitR Chal Out)),
    some (r₁, r₂) ∈ support (forkBR S P qH) →
      ∃ x₁ x₂ y₁ y₂, r₁ = some (x₁, x₂) ∧ r₂ = some (y₁, y₂) ∧
        S.stmtR y₁.forgery.2.2.1 = S.stmtR x₁.forgery.2.2.1 ∧
        S.fsR.TranscriptPair (S.stmtR x₁.forgery.2.2.1)
          (S.proofR x₁.forgery.2.2.1) (S.proofR y₁.forgery.2.2.1)

/-- **Joint extraction, composed variant** (top: `Jx.jointExtraction_composed`). For a prover
`P` making at most `q` random-oracle queries, with joint acceptance probability `ε`, `Q = q + 2`
and `h = |Chal|`: with `δ = ε (ε/Q − 1/h)`,
`δ (δ/Q − 1/h) ≤ Pr[the extractor returns (o, b₂, r₂) with ok o and A3b's pairs for o]`: `o`
passes the rest of the acceptance (`ok`), and there are a `B` transcript pair `(proofB o, b₂)`
for `stmtB o` and an `R` transcript pair `(proofR o, r₂)` for `stmtR o`. -/
def jointExtractionStatement (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    Prop :=
  ∀ (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
    let Q : ENNReal := q + 2
    let ε := Pr[= true | jointVerifyRun S P]
    let δ := ε * (ε / Q - FiatShamir.challengeSpaceInv Chal)
    δ * (δ / Q - FiatShamir.challengeSpaceInv Chal) ≤
      Pr[fun r => ∃ o b₂ r₂, r = some (o, b₂, r₂) ∧
          S.ok o = true ∧ A3bPairs S o (S.proofB o) b₂ (S.proofR o) r₂
        | jointExtractor S P q]

/-- **Soundness of the extractor** (top: `Jx.jointExtractor_sound`): every output `(o, b₂, r₂)`
of the extractor, for any prover and any `q`, has `ok o` and A3b's pairs for `o`. -/
def jointExtractorSoundStatement (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    Prop :=
  ∀ (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ) o b₂ r₂,
    some (o, b₂, r₂) ∈ support (jointExtractor S P q) →
      S.ok o = true ∧ A3bPairs S o (S.proofB o) b₂ (S.proofR o) r₂

end joint

end Jx
