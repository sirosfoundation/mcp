import VCVio.OracleComp.ProbComp.IndepProductEvents
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.EvalDist.ProbabilityNotation
import VCVio.EvalDist.EvalDistEq

/-! Section II. All randomness is explicit. Refusal is a returned value. -/
namespace CredProofs
open OracleComp ENNReal
noncomputable section

/-- §II, discrete probability laws. A program draws its own uniform inputs. -/
abbrev Law (X : Type) := ProbComp X

/-- §II, additive error allowances and nonnegative costs. -/
abbrev Cost := ℝ≥0∞

/-- §II.B, probability of an event on the unfiltered result. -/
def probability {X : Type} (p : Law X) (event : X → Prop) : Cost :=
  Pr{let x ← p}[event x]

/-- §II, statistical distance on observations with every event measurable. -/
def distance {X : Type} (p q : Law X) : Cost :=
  letI : MeasurableSpace X := ⊤
  measureETVDist p q

/-- §II.C, equality of laws without a choice of sampling implementation. -/
def sameLaw {X : Type} (p q : Law X) : Prop := p =ᵈ q

/-- §II.C, a supported draw of a discrete program. -/
def possible {X : Type} (p : Law X) (x : X) : Prop := x ∈ support p

/-- §V.C, expected nonnegative cost on the actual distribution. -/
def mean {X : Type} (p : Law X) (cost : X → Cost) : Cost :=
  ∑' x, probability p (· = x) * cost x

/-- §II.B, missing evidence is invalid. -/
def succeeds {X : Type} (ok : X → Prop) (out : Option X) : Prop :=
  ∃ x, out = some x ∧ ok x

end
end CredProofs
