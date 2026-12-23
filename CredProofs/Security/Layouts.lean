import CredProofs.Schemes.Layouts

/-! §VII and App. C. Fix the order at each signed position and keep the interval examples separate. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Layouts
open OracleComp ENNReal Schemes Primitives

theorem range : rangeOnly.positions rangeOnly.date = 1 := rfl

theorem separate :
    disjoint.positions disjoint.date = 1 ∧
    disjoint.positions ∘ disjoint.coefficients = ![(2 : Fin 6),3] ∧
    ∀ i, disjoint.coefficients i ≠ disjoint.date := by
  refine ⟨rfl, ?_, ?_⟩
  · funext i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> decide

theorem shared :
    overlap.positions overlap.date = 1 ∧
    overlap.positions ∘ overlap.coefficients = ![(2 : Fin 6),1] ∧
    overlap.coefficients 1 = overlap.date := by
  refine ⟨rfl, ?_, rfl⟩
  funext i
  fin_cases i <;> rfl

theorem intervals (m n : Fin 5 → Nat) (hm : m 3 = 1) (hn : n 3 = 2) :
    meets m 0 1 ∧ ¬ meets n 0 1 ∧ ¬ meets m 2 3 ∧ meets n 2 3 := by
  change (0 ≤ m 3 ∧ m 3 ≤ 1) ∧ ¬ (0 ≤ n 3 ∧ n 3 ≤ 1) ∧ ¬ (2 ≤ m 3 ∧ m 3 ≤ 3) ∧
    (2 ≤ n 3 ∧ n 3 ≤ 3)
  rw [hm, hn]
  decide

end CredProofs.Security.Layouts
