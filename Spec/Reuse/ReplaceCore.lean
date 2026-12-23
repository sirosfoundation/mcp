import Spec.Presentation.Installation

namespace Spec
open ENNReal OracleComp OracleSpec

/-- Coverage uses the same request, with potentially different keys,
witnesses and commitment samplers. Unpaid roles must retain both their
selected messages and their auxiliary input. -/
structure Counterparts (p : Nat) where
  Request : Type
  OldKey : Type
  NewKey : Type
  Old : Type
  New : Type
  Front : Type
  oldValid : Request → OldKey → Old → Prop
  newValid : Request → NewKey → New → Prop
  intact : Request → Old → New → Fin p → Prop
  family : Fin p → View
  oldCommit : Request → Old → ProbComp Front
  newCommit : Request → New → ProbComp Front
  oldSim : Request → OldKey → ProbComp Front
  newSim : Request → NewKey → ProbComp Front

noncomputable def paid {p : Nat} (pay : Fin p → Bool) (δ : Fin p → ℝ≥0∞) :=
  ∑ j, if pay j then δ j else 0

def Counterparts.Cover {p : Nat} (c : Counterparts p) (μ ν : ℝ≥0∞) : Prop :=
  ∀ x key y, c.newValid x key y → ∃ old t, ∃ pay : Fin p → Bool, ∃ δ : Fin p → ℝ≥0∞,
    c.oldValid x old t ∧ (∀ j, pay j = false → c.intact x t y j) ∧
    (∀ j, pay j = true → (c.family j).Private (δ j)) ∧
    paid pay δ + distance (c.oldCommit x t) (c.newCommit x y) + paid pay δ ≤ μ ∧
    distance (c.oldSim x old) (c.newSim x key) ≤ ν

structure Exchange (p : Nat) where
  old : View
  head : View
  installed : View
  coverage : Counterparts p

/-- Only honest comparisons invoke the former system. Both adversarial
games use the new core, the retained family and the new binding client. -/
def ReplaceCore {p : Nat} {L R : Game} {B : Binding}
    (h : Exchange p) (d : Routes L R B) (F c ε δ μ ν α η β : ℝ≥0∞) (s : ℕ) : Prop :=
  h.old.Failure F → h.head.Failure c → h.old.Private ε → h.head.Private δ →
  h.coverage.Cover μ ν → d.Requirements α η β s →
    h.installed.Failure (F + c + μ) ∧ h.installed.Private (δ + (μ + ε + ν)) ∧
    d.Result (α + (η + β)) s

end Spec
