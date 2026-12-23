import CredProofs.Model.Change

/-! §VI.B–C, transfer on the same public request. The replacement can
    change issuer and credential type. No old credential is given to a simulator. -/
namespace CredProofs.Paper
open Model Primitives
namespace Lem

/-- §VI.B, lem:optional-transfer, eq:optional-transfer. Only the real source
    pays the unavailability allowance ζ (binder ρ). Domination is on all events. -/
def optionalTransfer : Prop :=
  ∀ {A B C : Type} (x y : Law A) (cut : A → Option B) (p q : Law B)
    (x' y' : Law C) (k : B → Law C) (ε ρ α β : Cost),
    distance x y ≤ ε →
    (∀ e : B → Prop, probability x (fun z => succeeds e (cut z)) ≤ probability p e) →
    (∀ e : B → Prop, probability y (fun z => succeeds e (cut z)) ≤ probability q e) →
    probability x (fun z => cut z = none) ≤ ρ →
    distance x' (p >>= k) ≤ α → distance (q >>= k) y' ≤ β →
      distance p q ≤ ε + ρ ∧ distance x' y' ≤ ε + ρ + α + β

/-- §VI.B, lem:sandwich, eq:view. The lower bound holds for every simulator.
    The paper’s proj is s.retain. The upper bound requires the new core simulator. -/
def sandwich : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) k x w,
    s.eligible k x w → ∀ b : s.Simulator,
    let X := s.real x w
    let Y := s.simulated b x
    let gap := distance (s.retain <$> X) (s.retain <$> Y)
    gap ≤ distance X Y ∧
    ∀ h δ, s.corePrivate h δ → s.reconstructs h b x → distance X Y ≤ gap + δ

end Lem
namespace Transfer

/-- §VI.C, th:reuse, eq:reuse-completeness. The new core failure is
    averaged on the new input. The original side supplies a whole bound. -/
def reliability : Prop :=
  ∀ {c : Commitment} {L N : Nat} {f : Family c L N} {ms : f.Members}
    (old new : Side f ms) (F μ δ : Cost),
    old.installation.Reliable F →
    old.covers new (fun _ x y => distance (new.kept y) (old.kept x) ≤ μ) →
    (∀ q (y : new.Input q), new.valid y →
      new.installation.headFailure y.key (y.issuer,q) y.witness ≤ δ) →
    new.installation.Reliable (F + μ + δ)

/-- §VI.C, th:reuse, eq:transfer. A single counterpart covers both distances.
    Both simulators are fixed before the new input is quantified. -/
def privacy : Prop :=
  ∀ {c : Commitment} {L N : Nat} {f : Family c L N} {ms : f.Members}
    (old new : Side f ms) (xSim : old.installation.Simulator)
    (ySim : new.installation.Simulator) (head : new.core.Simulator)
    (ε μ ν δ : Cost),
    old.installation.Accurate xSim ε →
    old.covers new (fun _ x y => distance (new.kept y) (old.kept x) ≤ μ ∧
      distance (new.keptSim ySim y) (old.keptSim xSim x) ≤ ν) →
    new.installation.corePrivate head δ →
    (∀ q (y : new.Input q), new.valid y →
      new.installation.reconstructs head ySim (y.issuer,q)) →
    new.installation.Accurate ySim (ε + μ + ν + δ)

end Transfer

/-- §VI.C, th:reuse. The two implications have disjoint security premises. -/
def Th.reuse : Prop := Transfer.reliability ∧ Transfer.privacy

namespace Cor

/-- §VI.C, cor:selected. Matching only selected values and auxiliaries is
    enough for the real equality. The simulated part uses one common dummy. -/
def selected : Prop :=
  ∀ {c : Commitment} {L N : Nat} {f : Family c L N} {ms : f.Members}
    (old new : Side f ms) q (x : old.Input q) (y : new.Input q),
    old.valid x → new.valid y → old.selected new q x y → c.PublicHiding →
    sameLaw (new.kept y) (old.kept x) ∧
    ∀ (d : c.Message) (l : old.core.Simulator) (r : new.core.Simulator)
      (p : f.Simulator ms),
      sameLaw (new.keptSim (new.installation.dummy d r p) y)
        (old.keptSim (old.installation.dummy d l p) x)

/-- §VI.C, cor:fail. Charge core failure only where the retained tests pass. -/
def fail : Prop :=
  ∀ {c : Commitment} {L N : Nat} {f : Family c L N} {ms : f.Members}
    (old new : Side f ms) (F μ δ : Cost),
    δ ≤ 1 → old.installation.Reliable F →
    old.covers new (fun q x y =>
      new.installation.predicateFailure (y.issuer,q) y.witness ≤
        old.installation.predicateFailure (x.issuer,q) x.witness + μ) →
    (∀ q (y : new.Input q), new.valid y →
      new.installation.fixedFailure y.key (y.issuer,q) y.witness δ) →
    let b := min 1 (F + μ)
    new.installation.Reliable (b + (1-b) * δ)

end Cor
end CredProofs.Paper
