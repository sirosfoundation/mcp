-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Table.Cost
import Star.Statements

/-!
# 3.8 (T) The star lemma on a table

`starTable : starTableStatement`: for every table `T` of run outputs whose accepted entries are
accepted by every proof at its position, `tableStar` (the star algorithm `starCore` with every
rerun a counted look-up in `T`) satisfies
* success: `Pr_c[acc] − m'·P/N ≤ Pr[success]` (`tableStar_success`);
* cost: at most `1 + m'·P` look-ups in expectation, the base look-up included (`tableStar_cost`);
* shape: each output is an accepted centre and, per proof, a good rerun at the base position with
  a new value (`tableStar_shape`).
-/

namespace Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]

/-- **(T) The star lemma on a table.** -/
theorem starTable : starTableStatement (Chal := Chal) := by
  intro m' P α T acc idx ver hT
  exact ⟨tableStar_success T acc idx ver hT, tableStar_cost T acc idx ver hT,
    fun _ _ _ h => tableStar_shape T acc idx ver h⟩

end Star
