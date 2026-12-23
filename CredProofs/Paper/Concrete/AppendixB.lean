import CredProofs.Schemes.Layouts

/-! §§VII.B, B and C.A. Only the paper-specified arithmetic and layouts.
    Native readers, rates and reporter obligations have separate statements. -/
namespace CredProofs.Paper.Layout
open Schemes

/-- §B.A, the range-only position follows J[S] from the paper. -/
def date : Prop := rangeOnly.positions rangeOnly.date = 1

/-- §B.C, the DATE and coefficient positions are disjoint, in coefficient order. -/
def separate : Prop :=
  disjoint.positions disjoint.date = 1 ∧
  disjoint.positions ∘ disjoint.coefficients = ![(2 : Fin 6),3] ∧
  ∀ i, disjoint.coefficients i ≠ disjoint.date

/-- §VII.B, eq:tagged-reuse. Changing the layout also reverses coefficient order. -/
def shared : Prop :=
  overlap.positions overlap.date = 1 ∧
  overlap.positions ∘ overlap.coefficients = ![(2 : Fin 6),1] ∧
  overlap.coefficients 1 = overlap.date

/-- §C.A, fixed positions and records. Only the eligibility truth table,
    without a claim about successful issuance or the range proof. -/
def intervals : Prop :=
  ∀ m n : Fin 5 → Nat, m 3 = 1 → n 3 = 2 →
    meets m 0 1 ∧ ¬ meets n 0 1 ∧ ¬ meets m 2 3 ∧ meets n 2 3

/-- §C.A, five signed positions and two unchanged rows. The core supplies
    a fresh preparation for each issued holder at every nonce. The local
    DATE completeness rule extends that preparation on eligible requests.
    Recovery rules out an individual row, never every row in the log. -/
def eligible : Prop :=
  ∀ {H N T Z : Type} (log : List (H × (Fin 5 → Nat)))
    (prep : H → (Fin 5 → Nat) → N → Law T)
    (present : T → Nat → Nat → Law Z) (ok : N → Nat → Nat → Z → Prop)
    (explains : (H × (Fin 5 → Nat)) → Nat → Nat → Z → Prop)
    (ready : T → Prop) (a b : H × (Fin 5 → Nat)),
    a ∈ log → b ∈ log → a.2 0 = b.2 0 → a.2 1 = b.2 1 →
    a.2 3 = 1 → b.2 3 = 2 →
    (∀ x ∈ log, x.2 3 ≤ 3) →
    (∀ x ∈ log, ∀ n, ∃ t, possible (prep x.1 x.2 n) t ∧ ready t) →
    (∀ x ∈ log, ∀ n t, possible (prep x.1 x.2 n) t → ready t →
      ∀ l u, l < u → u ≤ 3 → meets x.2 l u →
        ∃ z, possible (present t l u) z ∧ ok n l u z) →
    (∀ x ∈ log, ∀ l u z, explains x l u z → meets x.2 l u) →
    ∀ n, (∃ z, possible (prep a.1 a.2 n >>= fun t => present t 0 1) z ∧ ok n 0 1 z) ∧
      (∃ z, possible (prep b.1 b.2 n >>= fun t => present t 2 3) z ∧ ok n 2 3 z) ∧
      (∀ z, ¬ explains b 0 1 z) ∧ (∀ z, ¬ explains a 2 3 z)

end CredProofs.Paper.Layout
