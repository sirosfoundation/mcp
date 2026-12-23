import CredProofs.Theory.Trees.Faithful

/-! App. D.C. Averaging the accepted centre over the eager table. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
/-- An accepted run output is accepted by every proof at its own position. -/
theorem accRun_hT [DecidableEq Chal] (S : StarSetting m Stmt Proof Commit H Chal Out) {q : ℕ}
    (F : (Fin (q + m) → Chal) → RunOut m q Out) :
    ∀ c, accRun S c (F c) = true →
      ∀ i, ∃ j, (F c).idx i = some j ∧ verRun S i (F c) (c j) = true := by
  intro c h i
  simp only [accRun, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const] at h
  have hi := h.2 i
  cases hj : (F c).idx i with
  | none => rw [hj] at hi; cases hi
  | some j =>
      rw [hj] at hi
      simp only [goodAt, hj, decide_true, Bool.true_and] at hi
      exact ⟨j, rfl, hi⟩

theorem accRun_ok [DecidableEq Chal] (S : StarSetting m Stmt Proof Commit H Chal Out) {q : ℕ}
    {c : Fin (q + m) → Chal} {r : RunOut m q Out} (h : accRun S c r = true) :
    S.ok r.out = true := by
  simp only [accRun, Bool.and_eq_true] at h
  exact h.1

theorem coins_run_any {σ β : Type} (oa : ProbComp β) (s : σ) :
    (simulateQ (coins (S := σ)) oa).run s = (·, s) <$> oa := by
  simp [coins, simulateQ_liftTarget]

/-- **Each entry of the eager table is a run of `posRun`.** -/
theorem eagerTable_entry [DecidableEq H] [Inhabited Chal] [Fintype Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (P : OracleComp (ProverSpec H Chal) Out)
    (q : ℕ) (c : Fin (q + m) → Chal) :
    ((fun F => F c) <$> fixedTape.eagerTable (posRun S P q)) =ᵈ posRun S P q c := by
  refine (ResetPolicy.eagerTable_marginal fixedTape (posRun S P q) c).trans ?_
  change (do (simulateQ (coins (S := Unit)) (posRun S P q c)).run' (← pure ())) =ᵈ _
  rw [StateT.run'_eq, coins_run_any, Functor.map_map]
  simp

end Star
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
end Star

end CredProofs.Model.Trees
