-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.ForkB.AccBound

/-!
# 2.2b The first fork: bound in `ε`; `fb` is monotone

With `qH = q + 1`, the fork-point probability of `runJ` is `ε` (`acceptance`, 1.4), and
`(qH : ℝ≥0∞) + 1 = q + 2 = Q`; so `forkBAccBound` gives `fb Q (1/h) ε ≤ Pr[forkB succeeds]`
(**`forkB_bound`**, the top theorem for `forkBBoundStatement`). `fbMonotone` is used in Phase 4.
-/

open OracleComp OracleSpec

namespace Jx

/-- **`fb Q hInv` is monotone** (`fbMonotoneStatement`). -/
theorem fbMonotone : fbMonotoneStatement := by
  intro Q hInv a b hab
  exact mul_le_mul' hab (tsub_le_tsub_right (ENNReal.div_le_div_right hab Q) hInv)

variable {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}

variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Inhabited Out] [Inhabited Chal] [SampleableType Chal] [Fintype Chal]

/-- **First fork, bound in `ε`** (`forkBBoundStatement`; top theorem). -/
theorem forkB_bound (S : Setting StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    forkBBoundStatement S := by
  intro P q hP
  letI : IsUniformSpec ((Unit →ₒ Chal) : OracleSpec _) := IsUniformSpec.ofFintypeInhabited _
  have hacc := acceptance S P q hP
  have hb := forkBAccBound S P (q + 1)
  rw [← hacc]
  have hQ : ((q + 1 : ℕ) : ENNReal) + 1 = (q : ENNReal) + 2 := by
    push_cast; ring
  rw [hQ] at hb
  exact hb

end Jx
