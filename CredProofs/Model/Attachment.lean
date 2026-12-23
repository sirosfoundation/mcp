import CredProofs.Model.Contracts

/-! §IV.E. One fresh predicate at existing signed positions. The actual
    simulator draws both setups before the proof stage. -/
namespace CredProofs.Model
open Installation Primitives
variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L}

/-- §IV.E, reuse the ordinary member interface for one added occurrence. -/
def singletonMember (f : Family c L N) (p : Predicate c.Message f.Context L) : Family c L N :=
  ⟨f.Context,1,fun _ => p⟩

/-- §IV.E, choose a local proof system and its ordered positions independently of issuance. -/
structure Attachment (f : Family c L N) where
  predicate : Predicate c.Message f.Context L
  slots : Fin predicate.arity → Fin N
  argument : predicate.Input
  system : (singletonMember f predicate).MemberSystem (0 : Fin 1)

namespace Attachment
variable (p : Attachment f)

/-- §IV.E, eligibility of the new predicate on this record. -/
def valid (q : f.Request) (m : Fin L → c.Message) (v : p.predicate.Auxiliary) : Prop :=
  Function.Injective p.slots ∧
  p.predicate.supported (q.positions ∘ p.slots) p.argument q.context ∧
  p.predicate.holds (q.positions ∘ p.slots) p.argument (m ∘ q.positions ∘ p.slots) v

/-- §IV.E, no change to the context or the vector of commitments. -/
def question (q : f.Request) (C : Fin N → c.Word) :
    (singletonMember f p.predicate).LocalInput (0 : Fin 1) :=
  ⟨q.positions ∘ p.slots,C ∘ p.slots,p.argument,q.context,C⟩

/-- §IV.E, the extra member receives its selected original openings. -/
def evidence (q : f.Request) (m : Fin L → c.Message) (ρ : Fin N → c.Coin)
    (v : p.predicate.Auxiliary) : (singletonMember f p.predicate).LocalWitness (0 : Fin 1) :=
  ⟨m ∘ q.positions ∘ p.slots,ρ ∘ p.slots,v⟩

variable (s : Installation f a)

/-- §IV.E, draw both published setups before the common preparation.
    The added proof is run even on a retained refusal. -/
def display (x : Statement f I) (w : Witness f a) (v : p.predicate.Auxiliary) :
    Law (s.View × p.system.View) := do
  let pp ← s.setup
  let hp ← p.system.setup
  let ρ ← c.tape N
  let π ← s.atTape pp x w ρ
  let z ← p.system.prove hp pp.1 (p.question x.2 π.1) (p.evidence x.2 w.messages ρ v)
  return ((pp,π),hp,z)

/-- §IV.E, both simulators sample public parameters before using the statement. -/
def simulate (x : Statement f I) (b : s.Simulator) (h : p.system.Simulator) :
    Law (s.View × p.system.View) := do
  let pp ← b.setup
  let hp ← h.setup
  let π ← b.run pp x
  return ((pp,π),hp,← h.run hp pp.1 (p.question x.2 π.1))

variable (k : a.Key) (x : Statement f I) (w : Witness f a)
  (b : s.Simulator) (v : p.predicate.Auxiliary) (h : p.system.Simulator)

/-- §IV.E, factor through the original preparation. Verification acts on
    the submitted packet and both released local outcomes. -/
def edit : Edit where
  Source := s.View
  Kept := s.View
  Extra := p.system.View
  Preparation := c.Parameter × (Fin N → c.Coin)
  real := s.real x w
  simulated := s.simulated b x
  oldAccept y := s.verify k y.1 x y.2
  drop := id
  passes y := s.verify k y.1 x y.2
  draw := do return (← c.setup,← c.tape N)
  retain t := do
    let pp := (t.1,← s.core.setup,← f.setup s.members)
    return (pp,← s.atTape pp x w t.2)
  attach t := p.system.real t.1 (p.question x.2 (commitments t.1 x.2 w.messages t.2))
    (p.evidence x.2 w.messages t.2 v)
  check y z := p.system.accepts () z.1 y.1.1 (p.question x.2 y.2.1) z.2
  appendSim y := p.system.simulated h y.1.1 (p.question x.2 y.2.1)

/-- §IV.E, the local relation and public simulator are exactly those of the new member. -/
def added : Added (p.edit s k x w b v h) where
  U := c.Parameter
  X := (singletonMember f p.predicate).LocalInput (0 : Fin 1)
  W := (singletonMember f p.predicate).LocalWitness (0 : Fin 1)
  setup := c.setup
  project y := (y.1.1,p.question x.2 y.2.1)
  input t := (t.1,p.question x.2 (commitments t.1 x.2 w.messages t.2),
    p.evidence x.2 w.messages t.2 v)
  valid u := (singletonMember f p.predicate).localRelation u (0 : Fin 1)
  honest := p.system.real
  simulated := p.system.simulated h
  verify u e z := p.system.accepts () z.1 u e z.2

end Attachment
end CredProofs.Model
