import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.Constructions.SampleableType
import VCVio.EvalDist.ProbabilityBounds
import VCVio.EvalDist.MeasureTVDist.Basic

/-!
The client can choose its packet after receiving the public parameters.
The tape type is universally quantified. The reader is chosen for that client,
before the experiment draws its tape. There is no computational assumption
implicit in the word "eligible".
-/
namespace Spec
open OracleComp OracleSpec ENNReal MeasureTheory

structure Game where
  Client : Type → Type
  Reader : Type → Type
  eligible : ∀ T, Client T → Prop
  allowed : ∀ T, Client T → Reader T → Prop
  loss : ∀ T, Client T → Reader T → ℝ≥0∞

def Game.Returns (g : Game) {T} (p : g.Client T) (ε : ℝ≥0∞) : Prop :=
  ∃ e, g.allowed T p e ∧ g.loss T p e ≤ ε

def Game.Knowledge (g : Game) (ε : ℝ≥0∞) : Prop :=
  ∀ T (p : g.Client T), g.eligible T p → g.Returns p ε

/-- Only the final reporting program is charged. -/
structure Binding where
  Client : Type
  allowed : Client → Prop
  advantage : Client → ℝ≥0∞

def Binding.Secure (b : Binding) (β : ℝ≥0∞) : Prop :=
  ∀ p, b.allowed p → b.advantage p ≤ β

/-- A proof system's observable experiment includes setup. The simulator
sees the common input and statement but no witness. -/
structure View where
  Common : Type
  Statement : Type
  Witness : Type
  Output : Type
  valid : Common → Statement → Witness → Prop
  honest : Common → Statement → Witness → ProbComp Output
  simulate : Common → Statement → ProbComp Output
  accepts : Common → Statement → Output → Prop

noncomputable def distance {A : Type} (p q : ProbComp A) : ℝ≥0∞ :=
  let : MeasurableSpace A := ⊤
  measureETVDist p q

namespace View
variable (v : View)
def Complete : Prop := ∀ u x w, v.valid u x w →
  Pr{let z ← v.honest u x w}[v.accepts u x z] = 1

def Failure (ε : ℝ≥0∞) : Prop := ∀ u x w, v.valid u x w →
  Pr{let z ← v.honest u x w}[¬ v.accepts u x z] ≤ ε

def Private (δ : ℝ≥0∞) : Prop := ∀ u x w, v.valid u x w →
  distance (v.honest u x w) (v.simulate u x) ≤ δ

def FailureOn (setup : ProbComp v.Common) (ε : ℝ≥0∞) : Prop :=
  ∀ u ∈ support setup, ∀ x w, v.valid u x w →
    Pr{let z ← v.honest u x w}[¬ v.accepts u x z] ≤ ε

def PrivateOn (setup : ProbComp v.Common) (δ : ℝ≥0∞) : Prop :=
  ∀ u ∈ support setup, ∀ x w, v.valid u x w →
    distance (v.honest u x w) (v.simulate u x) ≤ δ
end View

structure System where
  view : View
  game : Game

def System.Laws (s : System) (ε δ : ℝ≥0∞) : Prop :=
  s.view.Complete ∧ s.game.Knowledge ε ∧ s.view.Private δ

end Spec
