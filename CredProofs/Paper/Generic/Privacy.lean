import CredProofs.Model.Change

/-! App. E.A. Real and simulated comparisons concern retained views.
    An equality of these projections says nothing by itself about the core proof. App. E (privacy), annexes/privacy.tex. -/
namespace CredProofs.Paper.Lem
open Model Primitives

/-- App. E.A, eq:coverage. With shared selected inputs and auxiliary witnesses
    the exact real cost is that of the joint commitment vector with setup. -/
def realCost : Prop :=
  ∀ {c : Commitment} {L N : Nat} {f : Family c L N} {ms : f.Members}
    (old new : Side f ms) q (x : old.Input q) (y : new.Input q),
    old.valid x → new.valid y → old.selected new q x y →
    distance (new.kept y) (old.kept x) =
      distance (new.installation.front (y.issuer,q) y.witness)
        (old.installation.front (x.issuer,q) x.witness)

/-- App. E.A, eq:coverage. Common conditional simulation is one kernel for the
    two projected views at the same request. The input pair stays visible. -/
def simulatedCost : Prop :=
  ∀ {U X : Type} (p q : Law U) (k : U → Law X),
    distance (do let z ← p; return (z,← k z)) (do let z ← q; return (z,← k z)) =
      distance p q

/-- App. E.A, lem:sandwich. The component simulator restores the full simulated law. -/
def restoreDummy : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) d h b x,
    s.reconstructs h (s.dummy d h b) x

/-- §VI.C and App. E.A, cor:fail. Exact disjoint split before applying bounds. -/
def split : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) k x w,
    s.eligible k x w → s.failure k x w = s.predicateFailure x w + s.additional k x w

/-- §VI.C, eq:coverage, all committed messages and the auxiliary
    witnesses agree. The entire retained real law is then unchanged. -/
def coverage : Prop :=
  ∀ {c : Commitment} {L N : Nat} {f : Family c L N} {ms : f.Members}
    (old new : Side f ms) q (x : old.Input q) (y : new.Input q),
    old.valid x → new.valid y → x.witness.auxiliary = y.witness.auxiliary →
    (∀ j, x.witness.messages (q.positions j) = y.witness.messages (q.positions j)) →
    distance (new.kept y) (old.kept x) = 0

end CredProofs.Paper.Lem
