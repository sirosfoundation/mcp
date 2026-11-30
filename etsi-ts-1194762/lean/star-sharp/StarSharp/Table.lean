-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import StarSharp.Success
import StarSharp.Cost

/-!
# S.7 (T′) The star lemma on a table, with position multiplicity `d` (P3)

`starTableSharp : starTableSharpStatement`: for every table `T` whose accepted entries are
accepted by every proof at its position, and with `PosMult T idx d`, `tableStar` satisfies
* success: `Pr_c[acc] − d·P/N ≤ Pr[success]` (`tableStar_success_sharp`);
* cost: at most `1 + d·P` look-ups in expectation (`tableStar_cost_sharp`);
* shape: as in (T) (`tableStar_shape`, imported).
-/

namespace Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]

/-- **(T′) The star lemma on a table, with position multiplicity `d`.** -/
theorem starTableSharp : starTableSharpStatement (Chal := Chal) := by
  intro m' P d α T acc idx ver hT hd
  exact ⟨tableStar_success_sharp T acc idx ver hT hd, tableStar_cost_sharp T acc idx ver hT hd,
    fun _ _ _ h => tableStar_shape T acc idx ver h⟩

end Star
