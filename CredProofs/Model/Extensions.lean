import CredProofs.Model.Projection
import CredProofs.Model.Ordered

/-! §IV.E, §V.A and App. B.A. The added predicate consumes existing
    commitments. The earlier success supplies one row, not a new sign call. App. B (composition), annexes/composition.tex. -/
namespace CredProofs.Model
open Primitives Installation

/-- App. B.A, an extra predicate operating on existing slots. -/
structure Extra (c : Commitment) (Context : Type) (L N : Nat) where
  predicate : Predicate c.Message Context L
  input : predicate.Input
  slots : Fin predicate.arity → Fin N

namespace Extra
variable {c : Commitment} {I : Type} {L N : Nat}
    {f : Family c L N} (p : Extra c f.Context L N)

/-- App. B.A, a member's actual independent return. -/
structure Returned where
  values : Fin p.predicate.arity → c.Message
  coins : Fin p.predicate.arity → c.Coin
  auxiliary : p.predicate.Auxiliary

/-- App. B.A, combine request domain checks and the predicate's own opening test. -/
def valid (u : c.Parameter) (q : f.Request) (C : Fin N → c.Word) (r : p.Returned) : Prop :=
  Function.Injective p.slots ∧
  p.predicate.supported (q.positions ∘ p.slots) p.input q.context ∧
  p.predicate.holds (q.positions ∘ p.slots) p.input r.values r.auxiliary ∧
  ∀ i, C (p.slots i) = c.commit u (r.values i) (r.coins i)

/-- App. B.A, compare against this very successful opening, without a new credential. -/
def conflict {a : Authentication c.Message I L} (u : c.Parameter) (q : f.Request)
    (e : Evidence f a) (r : p.Returned) : Prop :=
  ∃ i, c.conflict u ((e.1.messages (q.positions (p.slots i)),e.2 (p.slots i)),
    (r.values i,r.coins i))

end Extra

/-- §V.A, fresh tagged computation paired with the call from the existing table.
    The public output includes the entire table and any refusal. -/
structure Contact (A X Y : Type) where
  actual : Law Y
  fresh : Law X
  ideal : Law X
  merge : X → Y
  reads : X → List A
  occupied : List A
  coupling : Law (Y × X)

namespace Contact
variable {A X Y : Type} (d : Contact A X Y)

/-- §V.A, couple through the first read of a previously occupied address.
    Probability is taken over a fresh execution before seeing its address choices. -/
def consistent (m : Nat) (β : Cost) : Prop :=
  sameLaw (Prod.fst <$> d.coupling) d.actual ∧
  sameLaw (Prod.snd <$> d.coupling) d.fresh ∧
  d.occupied.length ≤ m ∧
  (∀ a ∈ d.occupied, probability d.fresh (fun y => a ∈ d.reads y) ≤ β) ∧
  ∀ z, possible d.coupling z → (∀ a ∈ d.occupied, a ∉ d.reads z.2) →
    z.1 = d.merge z.2

end Contact
end CredProofs.Model
