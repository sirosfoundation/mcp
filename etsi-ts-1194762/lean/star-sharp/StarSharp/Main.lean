-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import StarSharp.Table
import StarSharp.Bridge
import Star.Main

/-!
# S.8 (X′) and (C′): the star extractor with multiplicity `d` (P4)

The assembly of `starExtraction` and `starExtractorCost` (`Star/Main.lean`, `Star/Cost.lean`),
with (T′) in place of (T). The per-table bounds (`tableRun_success_sharp`,
`expectedCalls_tableRun_le_sharp`) need `PosMult F idx d`, which the bridge
(`eagerTablePosMult`) gives for every table `F` in the support of the eager table, not for every
`F`. So the integrands are compared almost everywhere (`lintegral_mono_ae` with VCV-io's
`ae_evalDist_of_forall_mem_support`), not everywhere.

    ε − d(q+m)/N = (average over eager tables F of Pr_c[accRun c (F c)]) − d(q+m)/N
                 ≤ average over F of (Pr_c[accRun c (F c)] − d(q+m)/N)
                 ≤ average over F of Pr[the star algorithm on F succeeds]   ((T′), F in the support)
                 = Pr[the extractor succeeds]
                 ≤ Pr[the extractor returns (o, π₂) with ok o and StarPairs S o π₂]   ((S))
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

omit [DecidableEq H] [Inhabited Chal] in
/-- The success of the star algorithm on one table with position multiplicity `d`. -/
theorem tableRun_success_sharp (S : StarSetting m Stmt Proof Commit H Chal Out) (q : ℕ)
    (F : (Fin (q + m) → Chal) → RunOut m q Out) {d : ℕ}
    (hF : PosMult F (fun i r => r.idx i) d) :
    Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun S c (F c) = true] -
        (d * (q + m) : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← outMap S <$> tableRun S q F}[r.1.isSome] := by
  have h := tableStar_success_sharp F (accRun S) (fun i r => r.idx i) (verRun S)
    (accRun_hT S F) hF
  have e : Pr{let r ← tableStar F (accRun S) (fun i r => r.idx i) (verRun S)}[r.1.isSome] =
      Pr{let r ← outMap S <$> tableRun S q F}[r.1.isSome] := by
    rw [tableStar_eq]
    simp only [outMap, Functor.map_map, Option.isSome_map]
  rw [← e]
  simpa only [Nat.cast_add] using h

omit [DecidableEq H] [Inhabited Chal] in
/-- The expected count of one table run with position multiplicity `d`. -/
theorem expectedCalls_tableRun_le_sharp (S : StarSetting m Stmt Proof Commit H Chal Out) (q : ℕ)
    (F : (Fin (q + m) → Chal) → RunOut m q Out) {d : ℕ}
    (hF : PosMult F (fun i r => r.idx i) d) :
    expectedCalls (outMap S <$> tableRun S q F) ≤ 1 + (d * (q + m) : ℝ≥0∞) := by
  have h1 := expectedCalls_map_output (fun r => r.map (algOut S)) (tableRun S q F)
  have h2 := expectedCalls_map_output
    (fun r : Option ((Fin (q + m) → Chal) × RunOut m q Out × (Fin m → Chal × RunOut m q Out)) =>
      r.map fun r => (r.1, fun i => (r.2.2 i).2)) (tableRun S q F)
  rw [show outMap S = fun z => ((fun r => r.map (algOut S)) z.1, z.2) from rfl, h1, ← h2,
    ← tableStar_eq, ← expRuns_eq_expectedCalls]
  have := tableStar_cost_sharp F (accRun S) (fun i r => r.idx i) (verRun S) (accRun_hT S F) hF
  simpa [Nat.cast_add] using this

/-- **(X′) Star extraction with multiplicity `d`.** -/
theorem starExtractionSharp (S : StarSetting m Stmt Proof Commit H Chal Out) (d : ℕ) :
    starExtractionSharpStatement S d := by
  intro hd P q hP
  let : MeasurableSpace ((Fin (q + m) → Chal) → RunOut m q Out) := ⊤
  have hε := posRunFaithful S P q hP
  calc _ = (∫⁻ F, Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun S c (F c) = true]
          ∂𝒟[fixedTape.eagerTable (posRun S P q)]) - (d * (q + m) : ℝ≥0∞) / Fintype.card Chal := by
        rw [avg_acc_eq S P q, hε]
    _ ≤ ∫⁻ F, (Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun S c (F c) = true] -
          (d * (q + m) : ℝ≥0∞) / Fintype.card Chal) ∂𝒟[fixedTape.eagerTable (posRun S P q)] :=
        lintegral_sub_le _ _ _
    _ ≤ ∫⁻ F, Pr{let r ← outMap S <$> tableRun S q F}[r.1.isSome]
          ∂𝒟[fixedTape.eagerTable (posRun S P q)] :=
        lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ fun F hF =>
          tableRun_success_sharp S q F (eagerTablePosMult S d hd P q F hF))
    _ = Pr{let r ← starExtractor S P q}[r.1.isSome] := by
        rw [(starExtractor_evalDistEq S P q).prEvent_eq, prEvent_bind_eq_lintegral_of_discrete]
    _ ≤ _ := by
        refine prEvent_mono_of_support _ _ _ fun r hr hsome => ?_
        obtain ⟨⟨o, π₂⟩, hr1⟩ := Option.isSome_iff_exists.mp hsome
        have hmem : (some (o, π₂), r.2) ∈ support (starExtractor S P q) := by
          rw [← hr1]; exact hr
        exact ⟨o, π₂, hr1, starExtractorSound S P q o π₂ r.2 hmem⟩

/-- **(C′) Cost with multiplicity `d`.** -/
theorem starExtractorCostSharp (S : StarSetting m Stmt Proof Commit H Chal Out) (d : ℕ) :
    starExtractorCostSharpStatement S d := by
  intro hd P q _
  rw [expRuns_eq_expectedCalls, expectedCalls_eq_of_evalDistEq (starExtractor_evalDistEq S P q)]
  let : MeasurableSpace ((Fin (q + m) → Chal) → RunOut m q Out) := ⊤
  rw [expectedCalls_bind]
  calc _ ≤ ∫⁻ _F, (1 + (d * (q + m) : ℝ≥0∞)) ∂𝒟[fixedTape.eagerTable (posRun S P q)] :=
        lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ fun F hF =>
          expectedCalls_tableRun_le_sharp S q F (eagerTablePosMult S d hd P q F hF))
    _ = _ := by rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]

end Star
