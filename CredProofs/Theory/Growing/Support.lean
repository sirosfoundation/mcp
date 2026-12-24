import CredProofs.Model.Contracts
import CredProofs.Model.Retained

/-! Scope of the mechanized statements. A bound for every common
parameter restricts to supported parameters, with the same loss. -/
namespace CredProofs.Theory.Growing
open Model Model.Installation Primitives

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} (s : Installation f a)

theorem supported_complete (C D : Cost)
    (core : ∀ k u x v, a.registered x.issuer k →
      coreRelation a k u x v → s.core.failure k u x v ≤ C)
    (suite : ∀ u x v, f.WellFormed x.1 → f.relation u x v →
      probability (f.view s.members u x v)
        (fun z => ¬ f.verify s.members z.1 u x z.2) ≤ D) :
    s.coreComplete C ∧ s.familyComplete D :=
  ⟨fun k u x v _ => core k u x v, fun u x v _ => suite u x v⟩

theorem supported_private (head : s.core.Simulator) (rest : f.Simulator s.members)
    (C D : Cost)
    (core : ∀ k u x v, a.registered x.issuer k → coreRelation a k u x v →
      distance (s.core.real u x v) (s.core.simulated head u x) ≤ C)
    (suite : ∀ u x v, f.WellFormed x.1 → f.relation u x v →
      distance (f.view s.members u x v) (f.simulation s.members rest u x) ≤ D) :
    s.corePrivate head C ∧ s.familyPrivate rest D :=
  ⟨fun k u x v _ => core k u x v, fun u x v _ => suite u x v⟩

end CredProofs.Theory.Growing
