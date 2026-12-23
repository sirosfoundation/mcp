import CredProofs.Model.Independent

/-! §VI.B–C, eq:view. A comparison fixes the suite, not the issuer or
    authentication. Its common output type contains every predicate proof. App. E (privacy), annexes/privacy.tex. -/
namespace CredProofs.Model
open Primitives
noncomputable section
variable {c : Commitment} {I : Type} {L N : Nat}
    {f : Family c L N} {a : Authentication c.Message I L}

namespace Family

/-- §VI.B, eq:view, the shared codomain of the two projections. -/
abbrev Retained (f : Family c L N) (ms : f.Members) :=
  c.Parameter × (Fin N → c.Word) × f.Parameters ms × f.Answers ms

/-- §VI.C, the retained rejection event is independent of the issuer proof. -/
def rejects (f : Family c L N) (ms : f.Members) (q : f.Request) (z : f.Retained ms) : Prop :=
  ¬ f.verify ms z.2.2.1 z.1 (q,z.2.1) z.2.2.2

end Family
namespace Installation
variable (s : Installation f a)

/-- §VI.B, lem:sandwich. Fill precisely the missing component and its parameters. -/
def restore (b : s.core.Simulator) (x : Statement f I)
    (z : f.Retained s.members) : Law s.View := do
  let h ← b.setup
  let y ← b.run h z.1 (coreInput x z.2.1)
  return ((z.1,h,z.2.2.1),z.2.1,y,z.2.2.2)

/-- §VI.B, a simulator obeys the required reconstruction identity. -/
def reconstructs (b : s.core.Simulator) (sim : s.Simulator) (x : Statement f I) : Prop :=
  sameLaw (s.simulated sim x) ((s.retain <$> s.simulated sim x) >>= s.restore b x)

/-- §IV.D, eq:local, core simulation on valid local inputs at supported u. -/
def corePrivate (b : s.core.Simulator) (δ : Cost) : Prop :=
  ∀ k u x v, possible c.setup u → a.registered x.issuer k →
    coreRelation a k u x v →
    distance (s.core.real u x v) (s.core.simulated b u x) ≤ δ

/-- §IV.D, eq:local, joint suite simulation on every valid opening. -/
def familyPrivate (b : f.Simulator s.members) (δ : Cost) : Prop :=
  ∀ u x v, possible c.setup u → f.WellFormed x.1 → f.relation u x v →
    distance (f.view s.members u x v) (f.simulation s.members b u x) ≤ δ

/-- §VI.C, uniform probability conditional on the actual preparation tape. -/
def fixedFailure (k : a.Key) (x : Statement f I) (w : Witness f a) (δ : Cost) : Prop :=
  ∀ u ρ, possible c.setup u → possible (c.tape N) ρ →
    s.core.failure k u (coreInput x (commitments u x.2 w.messages ρ)) (coreWitness w ρ) ≤ δ

/-- §VI.C, actual failure of the credential part, averaged over preparation. -/
def headFailure (k : a.Key) (x : Statement f I) (w : Witness f a) : Cost :=
  probability (s.real x w) fun z =>
    ¬ s.core.accepts k z.1.2.1 z.1.1 (coreInput x z.2.1) z.2.2.1

/-- §VI.C, real predicate failure. -/
def predicateFailure (x : Statement f I) (w : Witness f a) : Cost :=
  probability (s.retain <$> s.real x w) (f.rejects s.members x.2)

/-- §VI.C, cor:fail, additional failures exclude already failed predicates. -/
def additional (k : a.Key) (x : Statement f I) (w : Witness f a) : Cost :=
  probability (s.real x w) fun z =>
    ¬ f.rejects s.members x.2 (s.retain z) ∧
    ¬ s.core.accepts k z.1.2.1 z.1.1 (coreInput x z.2.1) z.2.2.1

/-- §VI.C, honest failure bound for every eligible input fixed before setup. -/
def Reliable (F : Cost) : Prop :=
  ∀ k x w, s.eligible k x w → s.failure k x w ≤ F

/-- App. E.A, keep setup and the entire commitment vector. -/
def front (x : Statement f I) (w : Witness f a) :=
  (fun z : s.View => (z.1.1,z.2.1)) <$> s.real x w

end Installation
end
end CredProofs.Model
