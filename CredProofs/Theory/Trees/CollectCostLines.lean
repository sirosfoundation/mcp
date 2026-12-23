import CredProofs.Theory.Trees.CollectCostWeights

/-! App. D.C. Weighting lines of challenge vectors at a fixed round position. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open ENNReal

namespace Socket

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] {P : ℕ}

/-- The line bound summed over every challenge vector, for a fixed position. -/
theorem weighted_collectCost_lines_le (h fail cost : (Fin P → Chal) → ℝ≥0∞)
    (hs : ∀ c, h c + fail c = 1) (r : ℕ) (j : Fin P) :
    ∑ c : Fin P → Chal, h c *
      collectCost (fun x => h (Function.update c j x)) (fun x => fail (Function.update c j x))
        (fun x => cost (Function.update c j x)) r (Finset.univ.erase (c j)) ≤
      (r : ℝ≥0∞) * ∑ c : Fin P → Chal, cost c := by
  cases P with
  | zero => exact Fin.elim0 j
  | succ p =>
    let centreCost (c : Fin (p + 1) → Chal) : ℝ≥0∞ :=
      h c * collectCost (fun x => h (Function.update c j x))
        (fun x => fail (Function.update c j x)) (fun x => cost (Function.update c j x))
        r (Finset.univ.erase (c j))
    have sum_lines (f : (Fin (p + 1) → Chal) → ℝ≥0∞) :
        ∑ c, f c = ∑ line : Fin p → Chal, ∑ x : Chal, f (j.insertNth x line) := by
      calc
        _ = ∑ a : Chal × (Fin p → Chal), f (j.insertNth a.1 a.2) :=
          ((Fin.insertNthEquiv (fun _ => Chal) j).sum_comp f).symm
        _ = ∑ x : Chal, ∑ line : Fin p → Chal, f (j.insertNth x line) := Fintype.sum_prod_type _
        _ = _ := Finset.sum_comm
    change (∑ c, centreCost c) ≤ (r : ℝ≥0∞) * ∑ c, cost c
    rw [sum_lines centreCost, sum_lines cost, Finset.mul_sum]
    refine Finset.sum_le_sum fun line _ => ?_
    simpa only [centreCost, Fin.update_insertNth, Fin.insertNth_apply_same] using
      weighted_collectCost_le (fun x => h (j.insertNth x line))
        (fun x => fail (j.insertNth x line)) (fun x => cost (j.insertNth x line))
        (fun x => hs (j.insertNth x line)) r Finset.univ

end Socket

end CredProofs.Model.Trees
