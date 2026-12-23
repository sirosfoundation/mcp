-- SPDX-License-Identifier: Apache-2.0
import Spec.Foundations.Games

/-! A single public question and a fixed valid witness. The simulation
is the one chosen by the system before the witness is fixed. The same
retained test can be used after changing either side of an installation. -/

namespace Spec
open OracleComp OracleSpec ENNReal
noncomputable section

structure Observation (A : Type) where
  real : ProbComp A
  simulated : ProbComp A
  reject : A → Prop

def View.observe (v : View) (u : v.Common) (x : v.Statement) (w : v.Witness) :
    Observation v.Output :=
  ⟨v.honest u x w, v.simulate u x, fun t => ¬ v.accepts u x t⟩

namespace Observation
variable {A B : Type} (x : Observation A) (y : Observation B)

def risk := Pr{let t ← x.real}[x.reject t]
def error := distance x.real x.simulated

/-- Only one-sided verification is needed to discard a component.
The two distributions are those of the full unfiltered observation. -/
def Projects (drop : A → B) : Prop :=
  (drop <$> x.real =ᵈ y.real) ∧ (drop <$> x.simulated =ᵈ y.simulated) ∧
  ∀ t, y.reject (drop t) → x.reject t

end Observation
end
end Spec
