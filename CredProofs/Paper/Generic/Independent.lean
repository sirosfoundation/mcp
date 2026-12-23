import CredProofs.Model.Contracts

/-! §IV.A–D. Supporting implications for sec:independent. -/
namespace CredProofs.Paper.Lem
open Model Model.Installation Primitives
variable {c : Commitment} {I : Type} {L N : Nat}
  {f : Family c L N} {a : Authentication c.Message I L}

/-- §IV.A, lines 44–46. Both component contracts imply the stage premises.
    The fixed eligible input precedes the shared draw. -/
def completeProjection : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) k x w (C F : Cost),
    s.eligible k x w → s.coreComplete C → s.familyComplete F →
    (s.stages k x w).requirements 0 C F

/-- §IV.B, lines 89–118. Preserve the actual structured tapes as well as
    the submissions. Lem.project gives the resulting two reader marginals. -/
def tapeProjection : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a) (key : I → a.Key)
    {T : Type} (t : Law T) (p : s.Writer T),
    sameLaw (do
      let h ← s.core.setup
      let v ← s.coreTape t
      return (h,v,s.submitCore key p h v)) (do
      let h ← s.setup
      let v ← t
      let z := p h v
      return (h.2.1,(h.1,h.2.2,v),h.1,coreInput z.1 z.2.1,z.2.2.1)) ∧
    sameLaw (do
      let h ← (f.game s.members).draw
      let v ← s.familyTape t
      return (h,v,s.projectFamily p h v)) (do
      let h ← s.setup
      let v ← t
      let z := p h v
      return ((h.1,h.2.2),(h.2.1,v),h.1,(z.1.2,z.2.1),z.2.2.2))

/-- §IV.D, the concrete independent execution provides all three execution
    hypotheses of th:direct-privacy, including separate refusal observations. -/
def visibleProjection : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a), s.independentVisible

end CredProofs.Paper.Lem
