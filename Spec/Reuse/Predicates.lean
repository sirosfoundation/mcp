import Spec.Presentation.Installation

namespace Spec
open ENNReal OracleComp OracleSpec

structure Extension where
  previous : View
  added : View
  finalView : View
  setup : ProbComp added.Common

/-- The retained request and witness must agree exactly. Old answers
used to demonstrate coverage need not be efficiently computable. -/
structure Projection (prior current : View) where
  CommonStatement : Type
  CommonWitness : Type
  oldCommon : current.Common → prior.Common
  oldRequest : prior.Statement → CommonStatement
  newRequest : current.Statement → CommonStatement
  oldWitness : prior.Witness → CommonWitness
  newWitness : current.Witness → CommonWitness

def Projection.Covers {a b : View} (p : Projection a b) : Prop :=
  ∀ u x w, b.valid u x w →
    ∃ y t, a.valid (p.oldCommon u) y t ∧ p.oldRequest y = p.newRequest x ∧
      p.oldWitness t = p.newWitness w

/-- Supported local laws price only the newly installed predicate. -/
def AddPredicate {L R : Game} {B : Binding} (e : Extension) (d : Routes L R B)
    (F γ ε σ α δ β : ℝ≥0∞) (s : ℕ) : Prop :=
  e.previous.Failure F → e.previous.Private ε →
  e.added.FailureOn e.setup γ → e.added.PrivateOn e.setup σ → F ≤ 1 → γ ≤ 1 →
  d.Requirements α δ β s →
    e.finalView.Failure (F + (1-F) * γ) ∧ e.finalView.Private (ε + σ) ∧
    d.Result (α + (δ + β)) s

def ReplacePredicate {L R : Game} {B : Binding} (e : Extension)
    (c : Projection e.previous e.finalView)
    (d : Routes L R B) (F γ ε σ α δ β : ℝ≥0∞) (s : ℕ) : Prop :=
  c.Covers → AddPredicate e d F γ ε σ α δ β s

/-- Removing a predicate may enlarge the honest domain. There is no
implication from knowledge of the larger conjunction to knowledge here. -/
structure Retention where
  publicGame : Game
  opened : Game
  forget : Forget publicGame opened
  issuer : Issuance
  prefixClient : PrefixClient opened issuer

def RemovePredicate (old kept : View) (c : Projection old kept)
    (d : Retention) (F ε α : ℝ≥0∞) (s : ℕ) : Prop :=
  old.Failure F → old.Private ε → c.Covers → d.opened.Knowledge α →
  d.opened.eligible _ d.prefixClient.client → d.issuer.calls s →
    kept.Failure F ∧ kept.Private ε ∧ d.publicGame.Knowledge α ∧
      ∃ e, d.issuer.Logged α s e
end Spec
