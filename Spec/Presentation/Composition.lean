import Spec.Credential.Issuance
import Spec.Credential.Core

namespace Spec
open ENNReal

/-- All functions here are data, including the eligibility tests. The
binding client is the one assembled with those very readers. -/
structure PublicClosure (g : Game) (b : Binding) where
  Role : Type
  Readers : ∀ T, g.Client T → Type
  localClient : ∀ T, g.Client T → Role → Prop
  admitted : ∀ T p, Readers T p → Prop
  assemble : ∀ T p, Readers T p → g.Reader T
  report : ∀ T p, Readers T p → b.Client

def PublicClosure.Closed {g : Game} {b : Binding} (c : PublicClosure g b) : Prop :=
  (∀ T p, g.eligible T p → ∀ i, c.localClient T p i) ∧
  (∀ T p, g.eligible T p → ∀ r, c.admitted T p r → g.allowed T p (c.assemble T p r)) ∧
  (∀ T p, g.eligible T p → ∀ r, c.admitted T p r → b.allowed (c.report T p r))

structure PrefixClosure (b : Binding) where
  Role : Type
  Readers : Type
  localClient : Role → Prop
  admitted : Readers → Prop
  report : Readers → b.Client

def PrefixClosure.Closed {b : Binding} (c : PrefixClosure b) : Prop :=
  (∀ i, c.localClient i) ∧ (∀ r, c.admitted r → b.allowed (c.report r))

structure Assembly (p : Nat) where
  core : System
  members : Fin p → System
  result : System
  issuer : Issuance
  binding : Binding
  presentation : PublicClosure result.game binding
  issuance : PrefixClosure binding
  Value : Type
  Front : Type
  shown : Value → ProbComp Front

/-- Qualify a selected member once. Pay for every occurrence. The
issuer and the public experiment have different closure requirements.
This statement schema requires a proof for the chosen installation. -/
def Composition {n p : Nat} (ρ : Fin n → Fin p) (a : Assembly p)
    (α δ₀ : ℝ≥0∞) (ε δ : Fin p → ℝ≥0∞) (β : ℝ≥0∞) (s : ℕ) : Prop :=
  a.core.Laws α δ₀ →
  (∀ j, j ∈ Set.range ρ → (a.members j).Laws (ε j) (δ j)) →
  a.presentation.Closed → a.issuance.Closed →
  (∀ x y, a.shown x =ᵈ a.shown y) → a.binding.Secure β → a.issuer.calls s →
    a.result.view.Complete ∧
    a.result.game.Knowledge (α + (∑ j, ε (ρ j)) + β) ∧
    a.result.view.Private (δ₀ + ∑ j, δ (ρ j)) ∧
    ∃ e, a.issuer.Recorded (α + (∑ j, ε (ρ j)) + β) s e
end Spec
