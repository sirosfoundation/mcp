-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Cost
import Star.Sound
import Star.PosRun.Faithful

/-!
# 4.4 (X) Star extraction: the main theorem

`starExtraction : starExtractionStatement S`. With `b = m(q+m)/N`:

    ε − b = (average over eager tables F of Pr_c[accRun c (F c)]) − b           (avg_acc_eq, (F))
          ≤ average over F of (Pr_c[accRun c (F c)] − b)                       (lintegral_sub_le)
          ≤ average over F of Pr[the star algorithm on F succeeds]              ((T), success)
          = Pr[the extractor succeeds]                                          (the lift)
          ≤ Pr[the extractor returns (o, π₂) with ok o and StarPairs S o π₂]    ((S))

The average acceptance over eager tables is the acceptance of the positional run on a uniform
vector: the two draws commute (`EvalDistEq.bind_bind_swap`), and each entry of the eager table is
a run of `posRun` (`eagerTable_entry`).
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- `∫(f − b) ≥ ∫f − b` under a computation's output measure. -/
theorem lintegral_sub_le {β : Type} [MeasurableSpace β] (mx : ProbComp β) (f : β → ℝ≥0∞)
    (b : ℝ≥0∞) : ∫⁻ x, f x ∂𝒟[mx] - b ≤ ∫⁻ x, (f x - b) ∂𝒟[mx] := by
  rw [tsub_le_iff_right]
  calc ∫⁻ x, f x ∂𝒟[mx] ≤ ∫⁻ x, ((f x - b) + b) ∂𝒟[mx] := lintegral_mono fun x => le_tsub_add
    _ = ∫⁻ x, (f x - b) ∂𝒟[mx] + b := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, evalDist_apply_univ_eq_one,
          mul_one]

omit [DecidableEq Chal] in
/-- Drawing the eager table and then a uniform centre is drawing a uniform centre and then a run
of `posRun` on it. -/
theorem eagerTable_centre_evalDistEq (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ) :
    (do let F ← fixedTape.eagerTable (posRun S P q)
        let c ← $ᵗ (Fin (q + m) → Chal)
        pure (c, F c)) =ᵈ
      (do let c ← $ᵗ (Fin (q + m) → Chal); let r ← posRun S P q c; pure (c, r)) := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun c => ?_
  have h := (eagerTable_entry S P q c).bind (g := fun r => (pure (c, r) : ProbComp _))
    (f := fun r => pure (c, r)) fun _ => EvalDistEq.refl _
  simpa only [bind_map_left] using h

/-- **The average acceptance over eager tables is the positional acceptance.** -/
theorem avg_acc_eq (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
    {_ : MeasurableSpace ((Fin (q + m) → Chal) → RunOut m q Out)}
    [DiscreteMeasurableSpace ((Fin (q + m) → Chal) → RunOut m q Out)] :
    ∫⁻ F, Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun S c (F c) = true]
        ∂𝒟[fixedTape.eagerTable (posRun S P q)] =
      Pr{let cr ← (do let c ← $ᵗ (Fin (q + m) → Chal); let r ← posRun S P q c; pure (c, r))}[
        accRun S cr.1 cr.2 = true] := by
  rw [← (eagerTable_centre_evalDistEq S P q).prEvent_eq, prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_congr fun F => ?_
  simp only [bind_pure_comp, Functor.map_map]

omit [DecidableEq H] [Inhabited Chal] in
/-- The success of the star algorithm on one table. -/
theorem tableRun_success (S : StarSetting m Stmt Proof Commit H Chal Out) (q : ℕ)
    (F : (Fin (q + m) → Chal) → RunOut m q Out) :
    Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun S c (F c) = true] -
        (m * (q + m) : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← outMap S <$> tableRun S q F}[r.1.isSome] := by
  have h := tableStar_success F (accRun S) (fun i r => r.idx i) (verRun S) (accRun_hT S F)
  have e : Pr{let r ← tableStar F (accRun S) (fun i r => r.idx i) (verRun S)}[r.1.isSome] =
      Pr{let r ← outMap S <$> tableRun S q F}[r.1.isSome] := by
    rw [tableStar_eq]
    simp only [outMap, Functor.map_map, Option.isSome_map]
  rw [← e]
  simpa only [Nat.cast_add] using h

/-- **(X) Star extraction: the main theorem.** -/
theorem starExtraction (S : StarSetting m Stmt Proof Commit H Chal Out) :
    starExtractionStatement S := by
  intro P q hP
  let : MeasurableSpace ((Fin (q + m) → Chal) → RunOut m q Out) := ⊤
  have hε := posRunFaithful S P q hP
  calc _ = (∫⁻ F, Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun S c (F c) = true]
          ∂𝒟[fixedTape.eagerTable (posRun S P q)]) - (m * (q + m) : ℝ≥0∞) / Fintype.card Chal := by
        rw [avg_acc_eq S P q, hε]
    _ ≤ ∫⁻ F, (Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun S c (F c) = true] -
          (m * (q + m) : ℝ≥0∞) / Fintype.card Chal) ∂𝒟[fixedTape.eagerTable (posRun S P q)] :=
        lintegral_sub_le _ _ _
    _ ≤ ∫⁻ F, Pr{let r ← outMap S <$> tableRun S q F}[r.1.isSome]
          ∂𝒟[fixedTape.eagerTable (posRun S P q)] :=
        lintegral_mono fun F => tableRun_success S q F
    _ = Pr{let r ← starExtractor S P q}[r.1.isSome] := by
        rw [(starExtractor_evalDistEq S P q).prEvent_eq, prEvent_bind_eq_lintegral_of_discrete]
    _ ≤ _ := by
        refine prEvent_mono_of_support _ _ _ fun r hr hsome => ?_
        obtain ⟨⟨o, π₂⟩, hr1⟩ := Option.isSome_iff_exists.mp hsome
        have hmem : (some (o, π₂), r.2) ∈ support (starExtractor S P q) := by
          rw [← hr1]; exact hr
        exact ⟨o, π₂, hr1, starExtractorSound S P q o π₂ r.2 hmem⟩

end Star
