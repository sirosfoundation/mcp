import CredProofs.Foundations.Law

/-! §§IV.A, V.A. A step can refuse. Even a refusal has an observable
    state. Each later step acts only on a live prefix. -/
namespace CredProofs.Model
noncomputable section

/-- §IV.A, th:complete. Staged experiment on one fixed eligible input.
    States carry all data needed for later calls, including shared coins. -/
structure Honest where
  Prepared : Type
  AfterCore : Type
  Result : Type
  prepare : Law Prepared
  head : Prepared → Law AfterCore
  rest : Prepared → AfterCore → Law Result
  prepared : Prepared → Prop
  headOK : Prepared → AfterCore → Prop
  restOK : Prepared → AfterCore → Result → Prop
  releasedAndAccepted : Prepared → AfterCore → Result → Prop

namespace Honest
variable (h : Honest)

/-- §IV.A, actual unfiltered outcome. -/
def run : Law (h.Prepared × h.AfterCore × h.Result) := do
  let p ← h.prepare
  let v ← h.head p
  return (p,v,← h.rest p v)

/-- §IV.A, eq:completeness. Any missing submission or rejection counts. -/
def failure : Cost :=
  probability h.run fun z => ¬ h.releasedAndAccepted z.1 z.2.1 z.2.2

/-- §IV.A, condition on earlier success events under the original draw.
    The product bounds also cover a stage reached with probability zero. -/
def requirements (prep head rest : Cost) : Prop :=
  probability h.prepare (fun p => ¬ h.prepared p) ≤ prep ∧
  probability h.run (fun z => h.prepared z.1 ∧ ¬ h.headOK z.1 z.2.1) ≤
    head * probability h.prepare h.prepared ∧
  probability h.run (fun z => h.prepared z.1 ∧ h.headOK z.1 z.2.1 ∧ ¬ h.restOK z.1 z.2.1 z.2.2) ≤
    rest * probability h.run (fun z => h.prepared z.1 ∧ h.headOK z.1 z.2.1) ∧
  ∀ p, possible h.prepare p → h.prepared p →
    ∀ v, possible (h.head p) v → h.headOK p v →
      ∀ r, possible (h.rest p v) r → h.restOK p v r → h.releasedAndAccepted p v r

end Honest

/-- §V.A, a finite sequence of state transitions. -/
def evolve {X : Type} (init : Law X) (step : Nat → X → Law X) : Nat → Law X
  | 0 => init
  | n+1 => evolve init step n >>= step n

/-- §V.A, the holder and verifier tables are both observable. -/
structure Report (P T : Type) where
  packet : Option P
  holder : T
  verdict : Option Bool
  verifier : T

/-- §V.A, visible report on a genuine refusal. -/
def refusal {P T : Type} (t : T) : Report P T := ⟨none,t,none,t⟩

end
end CredProofs.Model
