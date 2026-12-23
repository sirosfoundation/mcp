import CredProofs.Theory.Trees.CostNode
import CredProofs.Theory.Trees.CollectCostLines

/-! App. D.C. Average lookup cost of a tree node over its centre. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding ENNReal

namespace Socket

open CredProofs.Model.Trees.Star

variable {M P : ℕ} {Chal α : Type} [DecidableEq Chal] [Fintype Chal]
  (T : (Fin P → Chal) → α) (R₀ : List (RoundData M Chal)) (idx : Fin M → α → Option (Fin P))
  (ver : Fin M → α → Chal → Bool)

private theorem sum_treeBranchCost_le (ρ : RoundData M Chal) (R : List (RoundData M Chal)) :
    ∑ j : Fin P, ∑ c, treeBranchCost T R₀ idx ver ρ R j c ≤
      (P : ℝ≥0∞) * Fintype.card (Fin P → Chal) + ∑ c, treeNodeCost T R₀ idx ver R c := by
  rw [Finset.sum_comm]
  simp only [treeBranchCost, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin, mul_one]
  refine add_le_add (le_of_eq (mul_comm _ _)) (Finset.sum_le_sum fun c _ => ?_)
  cases hj : idx ρ.entry (T c) with
  | none => simp
  | some j =>
    rw [Finset.sum_eq_single j (fun i _ h => by simp [Ne.symm h]) (by simp)]
    simp

private theorem sum_treeNodeCost_cons_le (ρ : RoundData M Chal) (R : List (RoundData M Chal)) :
    ∑ c, treeNodeCost T R₀ idx ver (ρ :: R) c ≤ ∑ c, treeNodeCost T R₀ idx ver R c +
      (ρ.need : ℝ≥0∞) * ((P : ℝ≥0∞) * Fintype.card (Fin P → Chal) +
        ∑ c, treeNodeCost T R₀ idx ver R c) := by
  simp only [treeNodeCost_cons, Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j : Fin P, (ρ.need : ℝ≥0∞) * ∑ c, treeBranchCost T R₀ idx ver ρ R j c := by
      refine Finset.sum_le_sum fun j _ => ?_
      let h := treeBranchMass T R₀ idx ver ρ R j
      exact weighted_collectCost_lines_le h (fun c => 1 - h c)
        (treeBranchCost T R₀ idx ver ρ R j)
        (fun c => by rw [add_comm, tsub_add_cancel_of_le (treeBranchMass_le_one T R₀ idx ver ρ R j c)])
        ρ.need j
    _ = (ρ.need : ℝ≥0∞) * ∑ j : Fin P, ∑ c, treeBranchCost T R₀ idx ver ρ R j c :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_right (sum_treeBranchCost_le T R₀ idx ver ρ R) _

omit [DecidableEq Chal] [Fintype Chal] in
private theorem round_product_cast (R : List (RoundData M Chal)) :
    (R.map fun ρ => (ρ.need : ℝ≥0∞) + 1).prod =
      (((R.map fun ρ => ρ.need + 1).prod : ℕ) : ℝ≥0∞) := by
  induction R with
  | nil => simp
  | cons ρ R ih => simp [ih, Nat.cast_add, Nat.cast_mul]

omit [DecidableEq Chal] [Fintype Chal] in
private theorem round_product_pos (R : List (RoundData M Chal)) :
    0 < (R.map fun ρ => ρ.need + 1).prod := by
  induction R with
  | nil => simp
  | cons ρ R ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (Nat.succ_pos _) ih

omit [DecidableEq Chal] [Fintype Chal] in
private theorem round_budget_cons (ρ : RoundData M Chal) (R : List (RoundData M Chal)) :
    ((ρ.need : ℝ≥0∞) + 1) * ((P : ℝ≥0∞) * ((R.map fun ρ => (ρ.need : ℝ≥0∞) + 1).prod - 1))
      + (P : ℝ≥0∞) * ρ.need =
    (P : ℝ≥0∞) * (((ρ :: R).map fun ρ => (ρ.need : ℝ≥0∞) + 1).prod - 1) := by
  simp only [List.map_cons, List.prod_cons]
  rw [round_product_cast R]
  cases hR : (R.map fun ρ => ρ.need + 1).prod with
  | zero => exact (Nat.ne_of_gt (round_product_pos R) hR).elim
  | succ k =>
    rw [Nat.cast_succ]
    have hproduct : ((ρ.need : ℝ≥0∞) + 1) * ((k : ℝ≥0∞) + 1) =
        ((ρ.need : ℝ≥0∞) + 1) * (k : ℝ≥0∞) + (ρ.need : ℝ≥0∞) + 1 := by ring
    rw [hproduct, ENNReal.add_sub_cancel_right one_ne_top, ENNReal.add_sub_cancel_right one_ne_top]
    ring

/-- The expected additional lookups under a uniform initial centre are at most
`P` times the difference between the product of the `need + 1` factors and one. -/
theorem treeNodeCost_avg_le [Nonempty Chal] (R : List (RoundData M Chal)) :
    (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ * ∑ c, treeNodeCost T R₀ idx ver R c ≤
      (P : ℝ≥0∞) * ((R.map fun ρ => (ρ.need : ℝ≥0∞) + 1).prod - 1) := by
  let card : ℝ≥0∞ := Fintype.card (Fin P → Chal)
  have hc : card * card⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp [card]) (by simp [card])
  induction R with
  | nil => simp [treeNodeCost, treeNode]
  | cons ρ R ih =>
    let S := ∑ c, treeNodeCost T R₀ idx ver R c
    change card⁻¹ * S ≤ _ at ih
    change card⁻¹ * ∑ c, treeNodeCost T R₀ idx ver (ρ :: R) c ≤ _
    calc
      _ ≤ card⁻¹ * (S + (ρ.need : ℝ≥0∞) * ((P : ℝ≥0∞) * card + S)) :=
        mul_le_mul_right (sum_treeNodeCost_cons_le T R₀ idx ver ρ R) _
      _ = ((ρ.need : ℝ≥0∞) + 1) * (card⁻¹ * S) + (P : ℝ≥0∞) * ρ.need := by
        calc
          _ = ((ρ.need : ℝ≥0∞) + 1) * (card⁻¹ * S) +
              ((P : ℝ≥0∞) * ρ.need) * (card * card⁻¹) := by ring
          _ = _ := by rw [hc, mul_one]
      _ ≤ ((ρ.need : ℝ≥0∞) + 1) *
          ((P : ℝ≥0∞) * ((R.map fun ρ => (ρ.need : ℝ≥0∞) + 1).prod - 1)) + (P : ℝ≥0∞) * ρ.need :=
        add_le_add (mul_le_mul_right ih _) le_rfl
      _ = _ := round_budget_cons ρ R

end Socket

end CredProofs.Model.Trees
