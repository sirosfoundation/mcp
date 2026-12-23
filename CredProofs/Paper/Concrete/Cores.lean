import CredProofs.Schemes.Layouts

/-! §§VII.A, App. C and App. D.A. Only the paper-specified arithmetic and layouts.
    Native readers, rates and reporter obligations have separate statements. App. C (cores), annexes/cores.tex. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Paper.Layout
open Schemes

/-- App. C.A, the range-only position follows J[S] from the paper. -/
def date : Prop := rangeOnly.positions rangeOnly.date = 1

/-- App. C.C, the DATE and coefficient positions are disjoint, in coefficient order. -/
def separate : Prop :=
  disjoint.positions disjoint.date = 1 ∧
  disjoint.positions ∘ disjoint.coefficients = ![(2 : Fin 6),3] ∧
  ∀ i, disjoint.coefficients i ≠ disjoint.date

/-- §VII.A, eq:tagged-reuse. Changing the layout also reverses coefficient order. -/
def shared : Prop :=
  overlap.positions overlap.date = 1 ∧
  overlap.positions ∘ overlap.coefficients = ![(2 : Fin 6),1] ∧
  overlap.coefficients 1 = overlap.date

/-- App. D.A, fixed positions and records. Only the eligibility truth table,
    without a claim about successful issuance or the range proof. -/
def intervals : Prop :=
  ∀ m n : Fin 5 → Nat, m 3 = 1 → n 3 = 2 →
    meets m 0 1 ∧ ¬ meets n 0 1 ∧ ¬ meets m 2 3 ∧ meets n 2 3

end CredProofs.Paper.Layout
