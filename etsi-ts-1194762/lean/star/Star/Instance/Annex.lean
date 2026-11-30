-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Instance.Statements
import Star.Main

/-!
# 5.1 The annex instance: proofs

The annex setting's proof `0` is the BBS proof and proof `e + 1` the range proof of entry `e`;
their proof systems, statements and proofs reduce by definition (`annexFam`, `AnnexData.fs`,
`AnnexData.stmt`, `AnnexData.proof` are defined by pattern matching on `Fin (k + 1)`). So the star
pairs unfold to the BBS pair and the range pairs (`annexStarPairs_iff`), and the generic theorems
(`starExtraction`, `starExtractorCost`, `starExtractorSound`) specialize with `m = k + 1`.
-/

open OracleComp OracleSpec ENNReal

namespace Star

variable {k : ℕ} {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

/-- The star pairs of the annex setting, unfolded. -/
theorem annexStarPairs_iff (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    annexStarPairsIffStatement A := by
  intro o π₂
  constructor
  · intro h
    exact ⟨h 0, fun e => h e.succ⟩
  · rintro ⟨h0, hs⟩ i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨e + 1, he⟩ => exact hs ⟨e, Nat.lt_of_succ_lt_succ he⟩

/-- One extraction gives A3b for every entry, with the shared BBS pair. -/
theorem annexEntryPairs (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    annexEntryPairsStatement A := fun o π₂ h e =>
  have h' := (annexStarPairs_iff A o π₂).mp h
  ⟨h'.1, h'.2 e⟩

/-- **(V) The validity period** (`k = 2`). -/
theorem annexValidityPairs (A : AnnexData 2 StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    annexValidityPairsStatement A := fun o π₂ h =>
  ⟨annexEntryPairs A o π₂ h 0, annexEntryPairs A o π₂ h 1⟩

section extraction

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **The annex star extraction.** -/
theorem annexStarExtraction
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    annexStarExtractionStatement A := by
  intro P q hP
  have h := starExtraction (annexSetting A) P q
    ((isQueryBoundP_congr_pred fun t => by cases t <;> simp).mp hP)
  have hb : ((k + 1) * (q + k + 1) : ℝ≥0∞) = (((k + 1 : ℕ) : ℝ≥0∞) * (q + (k + 1 : ℕ))) := by
    push_cast; ring
  rw [hb]
  refine h.trans (prEvent_mono_of_support _ _ _ fun r _ hr => ?_)
  obtain ⟨o, π₂, h1, h2, h3⟩ := hr
  exact ⟨o, π₂, h1, h2, (annexStarPairs_iff A o π₂).mp h3⟩

/-- The cost of the annex star extractor. -/
theorem annexStarExtractorCost
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    annexStarExtractorCostStatement A := by
  intro P q hP
  have h := starExtractorCost (annexSetting A) P q
    ((isQueryBoundP_congr_pred fun t => by cases t <;> simp).mp hP)
  have hb : ((k + 1) * (q + k + 1) : ℝ≥0∞) = (((k + 1 : ℕ) : ℝ≥0∞) * (q + (k + 1 : ℕ))) := by
    push_cast; ring
  rw [hb]
  exact h

/-- The soundness of the annex star extractor. -/
theorem annexStarExtractorSound
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    annexStarExtractorSoundStatement A := by
  intro P q o π₂ n h
  obtain ⟨hok, hpairs⟩ := starExtractorSound (annexSetting A) P q o π₂ n h
  exact ⟨hok, (annexStarPairs_iff A o π₂).mp hpairs⟩

end extraction

end Star
