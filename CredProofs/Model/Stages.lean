import CredProofs.Model.Independent
import CredProofs.Model.Run

/-! §IV.A, eq:completeness. The fixed-input specialization with total
    commitment preparation, using the very same component operations. -/
namespace CredProofs.Model.Installation
open Primitives
variable {c : Commitment} {I : Type} {L N : Nat}
    {f : Family c L N} {a : Authentication c.Message I L}
    (s : Installation f a)

/-- §IV.A, a successful preparation contains public commitments and private coins. -/
abbrev Prepared (c : Commitment) (N : Nat) :=
  c.Parameter × (Fin N → c.Word) × (Fin N → c.Coin)

/-- §IV.A, independent preparation and two component calls.
    Their parameters can be sampled at the beginning of each call. -/
def stages (k : a.Key) (x : Statement f I) (w : Witness f a) : Honest where
  Prepared := Prepared c N
  AfterCore := s.core.View
  Result := f.Parameters s.members × f.Answers s.members
  prepare := do
    let u ← c.setup
    let ρ ← c.tape N
    return (u,commitments u x.2 w.messages ρ,ρ)
  head p := s.core.real p.1 (coreInput x p.2.1) (coreWitness w p.2.2)
  rest p _ := f.view s.members p.1 (x.2,p.2.1) (familyWitness x.2 w p.2.2)
  prepared p := coreRelation a k p.1 (coreInput x p.2.1) (coreWitness w p.2.2) ∧
    f.relation p.1 (x.2,p.2.1) (familyWitness x.2 w p.2.2)
  headOK p v := s.core.accepts k v.1 p.1 (coreInput x p.2.1) v.2
  restOK p _ y := f.verify s.members y.1 p.1 (x.2,p.2.1) y.2
  releasedAndAccepted p v y := s.verify k (p.1,v.1,y.1) x (p.2.1,v.2,y.2)

end CredProofs.Model.Installation
