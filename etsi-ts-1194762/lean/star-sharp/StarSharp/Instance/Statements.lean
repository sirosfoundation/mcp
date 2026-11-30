-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import StarSharp.Statements
import Star.Instance.Statements

/-!
# S.2 The annex instance with multiplicity 1: statements

For `A : AnnexData k …`, `annexSetting A` has `m = k + 1` proofs: the BBS proof (`0`, hash input
`.inl`) and `k` range proofs (`e + 1`, hash input `.inr`). The tags keep BBS inputs apart from
range inputs. Under `A.RangeStmtEntryInj` (range statements carry their entry, RP-7), no two
range proofs share a hash input either, so the multiplicity is `1`:
* `annexHashMultStatement`: `RangeStmtEntryInj A → HashMult (annexSetting A) 1`;
* `annexStarExtractionSharpStatement`: loss `(q + k + 1)/N`, in place of `(k+1)(q+k+1)/N`;
* `annexStarExtractorCostSharpStatement`: at most `1 + (q + k + 1)` expected complete runs, in
  place of `1 + (k+1)(q+k+1)`.
-/

open OracleComp OracleSpec ENNReal

namespace Star

variable {k : ℕ} {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

/-- Range statements that carry their entry give hash-input multiplicity `1`. -/
def annexHashMultStatement
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  A.RangeStmtEntryInj → HashMult (annexSetting A) 1

section extraction

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **The annex star extraction, multiplicity 1.** -/
def annexStarExtractionSharpStatement
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  A.RangeStmtEntryInj →
  ∀ (P : OracleComp (ProverSpec (HashIn StmtB CommitB StmtR CommitR) Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let b ← starVerifyRun (annexSetting A) P}[b = true] -
        ((q + k + 1) : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← starExtractor (annexSetting A) P q}[∃ o π₂, r.1 = some (o, π₂) ∧ A.ok o = true ∧
        A.fsB.TranscriptPair (A.stmtB o) (A.proofB o) (π₂ 0) ∧
          ∀ e : Fin k, A.fsR.TranscriptPair (A.stmtR e o) (A.proofR e o) (π₂ e.succ)]

/-- **The cost of the annex star extractor, multiplicity 1.** -/
def annexStarExtractorCostSharpStatement
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) : Prop :=
  A.RangeStmtEntryInj →
  ∀ (P : OracleComp (ProverSpec (HashIn StmtB CommitB StmtR CommitR) Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    expRuns (starExtractor (annexSetting A) P q) ≤ 1 + ((q + k + 1) : ℝ≥0∞)

end extraction

end Star
