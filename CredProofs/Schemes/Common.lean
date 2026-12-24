import CredProofs.Foundations.Law

/-! §VII, Appendices C–D. Operations on commitments, masks and reports. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Schemes
noncomputable section

/-- §VII.B, all point masses on a finite sample space are equal. -/
def uniform {X : Type} [Fintype X] (p : Law X) : Prop :=
  ∀ x, probability p (· = x) = (Fintype.card X : Cost)⁻¹

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- §VII.A. The disclosed coordinate of the six-message layout. -/
abbrev firstSigned : Fin 6 := 0

/-- App. C.A, randomization at two nonzero scalars. -/
def Randomization.points (signedPoint : G) (sig : G × F) (r₁ r₂ : Fˣ) :=
  let a := ((r₁ : F)*(r₂ : F)) • sig.1
  let d := (r₂ : F) • signedPoint
  (a,(r₁ : F) • d - sig.2 • a,d)

/-- §VII.C, S20, add the scalar challenge times the witness to a fresh mask. -/
def ScalarMask.response {V : Type} [AddCommGroup V] [Module F V] (mask secret : V) (c : F) :=
  (c,mask + c • secret)

/-- §VII.C, App. D, single union on the reporter experiment. -/
def Alternatives.bundled (p : Fin 5 → Prop) : Prop := ∃ i, p i

end
end CredProofs.Schemes
