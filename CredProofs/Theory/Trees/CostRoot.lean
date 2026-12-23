import CredProofs.Theory.Trees.Outputs
import CredProofs.Theory.Trees.LayoutBound

/-! App. D.C. From average root-node costs to the fixed-tape extractor cost. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Socket

open CredProofs.Model.Trees.Star

variable {M : ℕ} {Chal Out : Type}

/-- The product of per-round search factors is exactly the corrected size in the statement. -/
theorem LayoutProof.prod_roundCosts (lp : LayoutProof M Chal Out) :
    (lp.rounds.map fun ρ => (ρ.need : ℝ≥0∞) + 1).prod = (lp.sizeK' : ℝ≥0∞) := by
  cases lp with
  | pair i κ => simp [LayoutProof.rounds, LayoutProof.sizeK']
  | tree μ rnd ts A Q Pre tf stmtOf proofOf =>
    simp [LayoutProof.rounds, LayoutProof.sizeK', treeSizeK', List.map_ofFn, List.prod_ofFn,
      Function.comp_def]

section table

variable [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] {P n : ℕ} {α : Type}
  (T : (Fin P → Chal) → α) (rs : Fin n → List (RoundData M Chal))
  (acc : (Fin P → Chal) → α → Bool) (idx : Fin M → α → Option (Fin P))
  (ver : Fin M → α → Chal → Bool)

/-- Pay once for the centre. Stopping at a rejected centre or a failed slot only reduces cost. -/
theorem treeTableM_cost_of_nodes (B : Fin n → ℝ≥0∞)
    (hnode : ∀ t, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ * ∑ c,
      expectedCalls ((simulateQ (coins (S := ℕ) + counted T)
        (treeNode (rs t) idx ver (rs t) c (T c))).run 0) ≤ B t) :
    expectedCalls ((simulateQ (coins (S := ℕ) + counted T) (treeCoreM rs acc idx ver)).run 0) ≤
      1 + ∑ t, B t := by
  classical
  let node (c : Fin P → Chal) (t : Fin n) := treeNode (rs t) idx ver (rs t) c (T c)
  let C (t : Fin n) (c : Fin P → Chal) :=
    expectedCalls ((simulateQ (coins (S := ℕ) + counted T) (node c t)).run 0)
  have hc (c : Fin P → Chal) :
      expectedCalls (if acc c (T c) = true then
          (fun z => (z.1.map fun fs => (c, T c, fs), z.2)) <$>
            (simulateQ (coins (S := ℕ) + counted T) (untilFail (node c))).run 1
        else pure (none, 1)) ≤ 1 + ∑ t, C t c := by
    by_cases ha : acc c (T c) = true
    · rw [ite_eq_left ha]
      have hm := expectedCalls_map_output
        (fun y : Option (Fin n → List ℕ → α) => y.map fun fs => (c, T c, fs))
        ((simulateQ (coins (S := ℕ) + counted T) (untilFail (node c))).run 1)
      beta_reduce at hm
      rw [hm, ← Nat.zero_add 1, counted_run_add T _ 0 1, expectedCalls_shift, add_comm]
      simp only [Nat.cast_one]
      exact add_le_add le_rfl (expectedCalls_untilFail_le T (node c))
    · rw [ite_eq_right ha]
      simp
  rw [run_treeCoreM]
  let : MeasurableSpace (Fin P → Chal) := ⊤
  rw [expectedCalls_bind, lintegral_fintype]
  simp only [SampleableType.evalDist_uniformSample_singleton]
  let w := (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹
  have hw : ∑ _c : Fin P → Chal, w = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  calc _ ≤ ∑ c, (1 + ∑ t, C t c) * w := by
            refine Finset.sum_le_sum fun c _ => ?_
            gcongr
            exact hc c
    _ = 1 + ∑ t, w * ∑ c, C t c := by
        simp only [add_mul, one_mul, Finset.sum_add_distrib, hw, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_comm w]
    _ ≤ 1 + ∑ t, B t := add_le_add le_rfl (Finset.sum_le_sum fun t _ => hnode t)

end table

variable {Stmt Proof Commit : Fin M → Type} {H : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ} (Lay : TreeLayout M Chal Out n)

/-- Averaging over eager tables preserves a uniform upper bound on the number of reruns. -/
theorem treeExtractor_cost_of_tables (Pv : OracleComp (ProverSpec H Chal) Out) (q : ℕ) (B : ℝ≥0∞)
    (htab : ∀ F, expectedCalls (treeMRun S Lay q F) ≤ B) :
    expRuns (fixedTape.attempt (posRun S Pv q) (treeExtractor S Lay q)) ≤ B := by
  rw [expRuns_eq_expectedCalls, expectedCalls_eq_of_evalDistEq (treeExtractor_evalDistEq S Lay Pv q)]
  let : MeasurableSpace ((Fin (q + M) → Chal) → RunOut M q Out) := ⊤
  rw [expectedCalls_bind]
  calc _ ≤ ∫⁻ _F, B ∂𝒟[fixedTape.eagerTable (posRun S Pv q)] := by
          refine lintegral_mono fun F => ?_
          have hm := expectedCalls_map_output
            (fun y : Option ((Fin (q + M) → Chal) × RunOut M q Out ×
                (Fin n → List ℕ → RunOut M q Out)) =>
              y.map fun r => (r.2.1.out, fun t => treeWit S (Lay.proof t) (r.2.2 t)))
            (treeMRun S Lay q F)
          rw [show treeMOut S Lay = fun z => (z.1.map fun r => (r.2.1.out,
            fun t => treeWit S (Lay.proof t) (r.2.2 t)), z.2) from rfl, hm]
          exact htab F
    _ = B := by rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]

end Socket

end CredProofs.Model.Trees
