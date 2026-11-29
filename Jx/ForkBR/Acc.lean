-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.ForkBR.Reach

/-!
# 3.4 The second fork: its accepting probability

For a prover with at most `q` random-oracle queries and the budget `qH = q + 1`, the index `rIndex`
of a run of `forkB` is defined exactly when the run succeeded: the first trace of a success is a
trace of `runJ`, whose `R` input is in its log at a position `< q + 2` (`rIndex_isSome`, 1.4).
So the forking lemma's accepting probability for the second fork,
`∑ s, Pr[= some s | rIndex <$> forkB]`, is `Pr[forkB succeeds]` (`acc_forkBR_eq`).
-/

open OracleComp OracleSpec

namespace Jx

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Inhabited Out] [Inhabited Chal] [SampleableType Chal] [Fintype Chal]

/-- Under the query bound, `rIndex` of a run of `forkB` is defined exactly when it succeeded. -/
theorem probEvent_rIndex_isSome (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ)
    (hP : IsQueryBoundP P (· matches .inr _) q) :
    letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
    Pr[fun r => (rIndex S (q + 1) r).isSome | forkB S P (q + 1)] =
      Pr[fun r => r.isSome | forkB S P (q + 1)] := by
  letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
  refine probEvent_ext fun r hr => ?_
  rcases r with _ | ⟨x₁, x₂⟩
  · simp [rIndex]
  · have ht := (forkB_fst_facts S P (q + 1) hr).1
    simp [rIndex_isSome S P q hP ht x₂]

/-- **The accepting probability of the second fork** is `Pr[forkB succeeds]`. -/
theorem acc_forkBR_eq (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out)
    (P : OracleComp (ProverSpec StmtB CommitB StmtR CommitR Chal) Out) (q : ℕ)
    (hP : IsQueryBoundP P (· matches .inr _) q) :
    letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
    ∑ s, Pr[= some s | rIndex S (q + 1) <$> forkB S P (q + 1)] =
      Pr[fun r => r.isSome | forkB S P (q + 1)] := by
  letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
  rw [Log.sum_probOutput_some_eq]
  exact probEvent_rIndex_isSome S P q hP

end Jx
