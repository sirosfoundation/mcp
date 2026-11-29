-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Instance
import Star.Statements

/-!
# 5.0 The annex instance: statements

Approved by the annex session (Phase 5). For `A : AnnexData k …` (one BBS proof, proof `0`, and
`k` range proofs, proofs `1, …, k`), `annexSetting A` is a `StarSetting (k + 1)`; `N = |Chal|`.

* `annexStarPairsIffStatement`: the star pairs of the annex setting are a BBS transcript pair and,
  for each entry `e`, a range transcript pair.
* `annexStarExtractionStatement` (top): the main theorem for the annex setting,
  `ε_A − (k+1)(q+k+1)/N ≤ Pr[the extractor returns o with ok o, the BBS pair and every range
  pair]`, and its corollaries `annexStarExtractorCostStatement` (`1 + (k+1)(q+k+1)` expected runs)
  and `annexStarExtractorSoundStatement`.
* `A3b A o b₂ e r₂`: the A3b hypothesis of entry `e` (`a3b-transcript-pairs-p`): the BBS pair
  `(proofB o, b₂)` and entry `e`'s range pair `(proofR e o, r₂)`. `annexEntryPairsStatement`: one
  extraction gives `A3b` for every entry, with the shared BBS pair (DR-TOP per entry,
  `acl2/a7/date/top.lisp:809`). `annexValidityPairsStatement`: for `k = 2`, both A3b hypotheses
  of `dr-top-validity` (`top.lisp:1915–1916`).

DR-TOP's request, registry and issuer conditions are not Lean hypotheses: they stay on the ACL2
side, and the statements quantify over every `A`.
-/

open OracleComp OracleSpec ENNReal

namespace Star

variable {k : ℕ} {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

/-- **A3b for entry `e`**: the BBS transcript pair `(proofB o, b₂)` and entry `e`'s range
transcript pair `(proofR e o, r₂)`, for the statements of the one output `o`. -/
def A3b (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) (o : Out)
    (b₂ : ProofB) (e : Fin k) (r₂ : ProofR) : Prop :=
  A.fsB.TranscriptPair (A.stmtB o) (A.proofB o) b₂ ∧
    A.fsR.TranscriptPair (A.stmtR e o) (A.proofR e o) r₂

/-- The star pairs of the annex setting, unfolded. -/
def annexStarPairsIffStatement
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  ∀ (o : Out) (π₂ : (i : Fin (k + 1)) → annexFam ProofB ProofR i),
    StarPairs (annexSetting A) o π₂ ↔
      A.fsB.TranscriptPair (A.stmtB o) (A.proofB o) (π₂ 0) ∧
        ∀ e : Fin k, A.fsR.TranscriptPair (A.stmtR e o) (A.proofR e o) (π₂ e.succ)

/-- One extraction gives A3b for every entry, with the shared BBS pair. -/
def annexEntryPairsStatement
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  ∀ (o : Out) (π₂ : (i : Fin (k + 1)) → annexFam ProofB ProofR i),
    StarPairs (annexSetting A) o π₂ → ∀ e : Fin k, A3b A o (π₂ 0) e (π₂ e.succ)

/-- **(V) The validity period** (`k = 2`): both A3b hypotheses of `dr-top-validity`. -/
def annexValidityPairsStatement
    (A : AnnexData 2 StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  ∀ (o : Out) (π₂ : (i : Fin 3) → annexFam ProofB ProofR i),
    StarPairs (annexSetting A) o π₂ → A3b A o (π₂ 0) 0 (π₂ 1) ∧ A3b A o (π₂ 0) 1 (π₂ 2)

section extraction

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **The annex star extraction** (top). -/
def annexStarExtractionStatement
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  ∀ (P : OracleComp (ProverSpec (HashIn StmtB CommitB StmtR CommitR) Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let b ← starVerifyRun (annexSetting A) P}[b = true] -
        ((k + 1) * (q + k + 1) : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← starExtractor (annexSetting A) P q}[∃ o π₂, r.1 = some (o, π₂) ∧ A.ok o = true ∧
        A.fsB.TranscriptPair (A.stmtB o) (A.proofB o) (π₂ 0) ∧
          ∀ e : Fin k, A.fsR.TranscriptPair (A.stmtR e o) (A.proofR e o) (π₂ e.succ)]

/-- The cost of the annex star extractor. -/
def annexStarExtractorCostStatement
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  ∀ (P : OracleComp (ProverSpec (HashIn StmtB CommitB StmtR CommitR) Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    expRuns (starExtractor (annexSetting A) P q) ≤ 1 + ((k + 1) * (q + k + 1) : ℝ≥0∞)

/-- The soundness of the annex star extractor. -/
def annexStarExtractorSoundStatement
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  ∀ (P : OracleComp (ProverSpec (HashIn StmtB CommitB StmtR CommitR) Chal) Out) (q : ℕ) o π₂ n,
    (some (o, π₂), n) ∈ support (starExtractor (annexSetting A) P q) →
      A.ok o = true ∧ A.fsB.TranscriptPair (A.stmtB o) (A.proofB o) (π₂ 0) ∧
        ∀ e : Fin k, A.fsR.TranscriptPair (A.stmtR e o) (A.proofR e o) (π₂ e.succ)

end extraction

end Star
