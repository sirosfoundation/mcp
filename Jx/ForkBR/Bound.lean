-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.ForkBR.Acc

/-!
# 3.5 The second fork: bound

VCV-io's replay forking lemma `le_probEvent_isSome_forkReplay` applied to `forkB` (the main
computation of the second fork) with the fork index `rIndex`, reachable by `forkBRReachable`; its
accepting probability is `Pr[forkB succeeds]` (`acc_forkBR_eq`) and its slot count
`qb (q + 1) (Sum.inr ()) + 1 = q + 2 = Q` (**`forkBR_bound`**, the top theorem for
`forkBRBoundStatement`).
-/

open OracleComp OracleSpec

namespace Jx

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Inhabited Out] [Inhabited Chal] [SampleableType Chal] [Fintype Chal]

/-- **Second fork, bound** (`forkBRBoundStatement`; top theorem). -/
theorem forkBR_bound (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    forkBRBoundStatement S := by
  intro P q hP
  letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
  have h := le_probEvent_isSome_forkReplay (forkB S P (q + 1)) (qb (q + 1)) (Sum.inr ())
    (rIndex S (q + 1)) (forkBRReachable S P (q + 1))
  simp only at h
  rw [acc_forkBR_eq S P q hP] at h
  have hQ : ((qb (q + 1) (Sum.inr ()) + 1 : ℕ) : ENNReal) = (q : ENNReal) + 2 := by
    simp only [qb]; push_cast; ring
  rw [hQ] at h
  exact h

end Jx
