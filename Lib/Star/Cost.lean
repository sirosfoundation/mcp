-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Lift

/-!
# 4.2 (C) The cost of the star extractor

`starExtractorCost : starExtractorCostStatement S`. By the lift, the extractor's expected number
of complete runs is the average, over the eager table `F`, of the expected count of the star
algorithm on `F`; on every table that count is at most `1 + m(q+m)` (`tableStar_cost`, whose
hypothesis holds for every table, `accRun_hT`). The query bound is not needed.
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

omit [DecidableEq H] [Inhabited Chal] in
/-- The expected count of one table run. -/
theorem expectedCalls_tableRun_le (S : StarSetting m Stmt Proof Commit H Chal Out) (q : ℕ)
    (F : (Fin (q + m) → Chal) → RunOut m q Out) :
    expectedCalls (outMap S <$> tableRun S q F) ≤ 1 + (m * (q + m) : ℝ≥0∞) := by
  have h1 := expectedCalls_map_output (fun r => r.map (algOut S)) (tableRun S q F)
  have h2 := expectedCalls_map_output
    (fun r : Option ((Fin (q + m) → Chal) × RunOut m q Out × (Fin m → Chal × RunOut m q Out)) =>
      r.map fun r => (r.1, fun i => (r.2.2 i).2)) (tableRun S q F)
  rw [show outMap S = fun z => ((fun r => r.map (algOut S)) z.1, z.2) from rfl, h1, ← h2,
    ← tableStar_eq, ← expRuns_eq_expectedCalls]
  have := tableStar_cost F (accRun S) (fun i r => r.idx i) (verRun S) (accRun_hT S F)
  simpa [Nat.cast_add] using this

/-- **(C) Cost.** -/
theorem starExtractorCost (S : StarSetting m Stmt Proof Commit H Chal Out) :
    starExtractorCostStatement S := by
  intro P q _
  rw [expRuns_eq_expectedCalls, expectedCalls_eq_of_evalDistEq (starExtractor_evalDistEq S P q)]
  let : MeasurableSpace ((Fin (q + m) → Chal) → RunOut m q Out) := ⊤
  rw [expectedCalls_bind]
  calc _ ≤ ∫⁻ _F, (1 + (m * (q + m) : ℝ≥0∞)) ∂𝒟[fixedTape.eagerTable (posRun S P q)] :=
        lintegral_mono fun F => expectedCalls_tableRun_le S q F
    _ = _ := by rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]

end Star
