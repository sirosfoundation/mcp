import CredProofs.Theory.Trees.CostAverage
import CredProofs.Theory.Trees.CostRoot
import CredProofs.Theory.Trees.Extraction

/-! App. D.C. The named multi-round extractor meets its frozen success and expected-cost bounds. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding ENNReal

namespace Socket

open CredProofs.Model.Trees.Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ} (Lay : TreeLayout M Chal Out n)

/-- Expected complete prover reruns, including unsuccessful attempts. -/
theorem treeExtractor_costK' (Pv : OracleComp (ProverSpec H Chal) Out) (q : ℕ) :
    expRuns (fixedTape.attempt (posRun S Pv q) (treeExtractor S Lay q)) ≤
      1 + (q + M) * ∑ t, ((Lay.proof t).sizeK' - 1 : ℝ≥0∞) := by
  apply treeExtractor_cost_of_tables S Lay Pv q
  intro F
  rw [Finset.mul_sum]
  apply treeTableM_cost_of_nodes F (fun t => (Lay.proof t).rounds) (accRun S)
    (fun i z => z.idx i) (verRun S)
  intro t
  have h := treeNodeCost_avg_le F (Lay.proof t).rounds (fun i z => z.idx i) (verRun S)
    (Lay.proof t).rounds
  simpa only [treeNodeCost, LayoutProof.prod_roundCosts, Nat.cast_add] using h

/-- Full extraction with the original success bound and the corrected K′ cost. -/
theorem treeExtractionK' (ℓ : ℕ) : treeExtractionStatementK' S Lay ℓ := by
  intro hc hb q Pv hPv
  exact ⟨treeExtractor_success S Lay hc hb q Pv hPv, treeExtractor_costK' S Lay Pv q⟩

end Socket

end CredProofs.Model.Trees
