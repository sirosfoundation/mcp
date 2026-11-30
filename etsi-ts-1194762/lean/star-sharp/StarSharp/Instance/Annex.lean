-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import StarSharp.Instance.Statements
import StarSharp.Main
import Star.Instance.Annex

/-!
# S.9 The annex instance with multiplicity 1: proofs (P5)

The annex setting's proof `0` hashes `.inl (stmtB o, firstMsg …)` and proof `e + 1` hashes
`.inr (stmtR e o, firstMsg …)` (`annex_hashOf_zero`, `annex_hashOf_succ`, by definition). So two
proofs with one hash input are both proof `0`, or both range proofs with equal range statements,
hence of the same entry under `RangeStmtEntryInj` (`annexHashMult`). With `d = 1` and `m = k + 1`,
(X′) and (C′) give loss `(q + k + 1)/N` and at most `1 + (q + k + 1)` expected complete runs; the
star pairs unfold as in `annexStarExtraction` (`annexStarPairs_iff`).
-/

open OracleComp OracleSpec ENNReal

namespace Star

variable {k : ℕ} {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

/-- Proof `0`'s hash input: the tagged BBS input. -/
theorem annex_hashOf_zero (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (h0 : 0 < k + 1) (o : Out) :
    (annexSetting A).hashOf ⟨0, h0⟩ o =
      .inl (A.stmtB o, A.fsB.firstMsg (A.stmtB o) (A.proofB o)) := rfl

/-- Proof `e + 1`'s hash input: the tagged range input of entry `e`. -/
theorem annex_hashOf_succ (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (e : ℕ) (he : e + 1 < k + 1) (o : Out) :
    (annexSetting A).hashOf ⟨e + 1, he⟩ o =
      .inr (A.stmtR ⟨e, Nat.lt_of_succ_lt_succ he⟩ o,
        A.fsR.firstMsg (A.stmtR ⟨e, Nat.lt_of_succ_lt_succ he⟩ o)
          (A.proofR ⟨e, Nat.lt_of_succ_lt_succ he⟩ o)) := rfl

/-- Range statements that carry their entry give hash-input multiplicity `1`. -/
theorem annexHashMult (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    annexHashMultStatement A := by
  intro hinj h
  refine (Set.ncard_le_one).mpr ?_
  rintro ⟨_ | e, he⟩ ⟨o, ho⟩ ⟨_ | e', he'⟩ ⟨o', ho'⟩
  · rfl
  · rw [annex_hashOf_zero] at ho
    rw [annex_hashOf_succ, ← ho] at ho'
    cases ho'
  · rw [annex_hashOf_succ] at ho
    rw [annex_hashOf_zero, ← ho] at ho'
    cases ho'
  · rw [annex_hashOf_succ] at ho ho'
    rw [← ho'] at ho
    have hee := hinj _ _ _ _ (Prod.mk.inj (Sum.inr.inj ho)).1
    simp only [Fin.mk.injEq] at hee
    subst hee
    rfl

section extraction

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **The annex star extraction, multiplicity 1.** -/
theorem annexStarExtractionSharp
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    annexStarExtractionSharpStatement A := by
  intro hinj P q hP
  have h := starExtractionSharp (annexSetting A) 1 (annexHashMult A hinj) P q
    ((isQueryBoundP_congr_pred fun t => by cases t <;> simp).mp hP)
  have hb : ((q + k + 1) : ℝ≥0∞) = (((1 : ℕ) : ℝ≥0∞) * (q + (k + 1 : ℕ))) := by
    push_cast; ring
  rw [hb]
  refine h.trans (prEvent_mono_of_support _ _ _ fun r _ hr => ?_)
  obtain ⟨o, π₂, h1, h2, h3⟩ := hr
  exact ⟨o, π₂, h1, h2, (annexStarPairs_iff A o π₂).mp h3⟩

/-- **The cost of the annex star extractor, multiplicity 1.** -/
theorem annexStarExtractorCostSharp
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    annexStarExtractorCostSharpStatement A := by
  intro hinj P q hP
  have h := starExtractorCostSharp (annexSetting A) 1 (annexHashMult A hinj) P q
    ((isQueryBoundP_congr_pred fun t => by cases t <;> simp).mp hP)
  have hb : ((q + k + 1) : ℝ≥0∞) = (((1 : ℕ) : ℝ≥0∞) * (q + (k + 1 : ℕ))) := by
    push_cast; ring
  rw [hb]
  exact h

end extraction

end Star
