import CredProofs.Schemes.Keyed

/-! §VII.C, App. D. Keyed reporter alternatives. See Evidence/Provenance.tsv for the source and changes. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Schemes.Residuals
open CredProofs.Primitives
noncomputable section

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- §VII.C, App. D, authentication, recovered holder secret, signed vector and openings. -/
structure Candidate (F G : Type) where
  tag : G
  exponent : F
  holder : F
  values : Fin 6 → F
  openings : Fin 2 → F × F

/-- §VII.C, App. D, Keyed reporter alternatives · Core. -/
abbrev Core (F G : Type) :=
  -- Authenticated candidate, issuer scalar, or holder and vector with zero numerator.
  Candidate F G ⊕ F ⊕ (F × (Fin 6 → F))

/-- §VII.C, App. D, the same tested report on one issuer ledger. -/
structure Returned (F G : Type) where
  core : Option (Core F G)
  wired : List (Fin 2 × (F × F) × List G)
  dateRelation : Option (F × F)

/-- §VII.C, App. D, pair, binding, DATE, issuer and numerator tests on the same returned value. -/
def tests (issuerBase holderBase issuer B : G) (Y : Fin 6 → G)
    (g b : G) (x : F) (log : List (G × (Fin 6 → F))) (z : Returned F G) :
    Fin 5 → Prop :=
  let point := fun h : F => h • holderBase
  let commit := fun a : F × F => a.1 • g + a.2 • b
  let pair := ∃ v, z.core = some (.inl v) ∧ v.tag ≠ 0 ∧ x+v.exponent ≠ 0 ∧
    (x+v.exponent) • v.tag = Keyed.numerator B Y (point v.holder) v.values ∧
    (point v.holder,v.values) ∉ log
  let conflict := ∃ v i a cs d, z.core = some (.inl v) ∧ (i,a,cs) ∈ z.wired ∧ d ∈ cs ∧
    a ≠ v.openings i ∧ commit a = d ∧ commit (v.openings i) = d ∧
    commit (a.1 - (v.openings i).1, a.2 - (v.openings i).2) = 0
  let date := ∃ a, z.dateRelation = some a ∧ a.1 ≠ 0 ∧ commit a = 0
  let scalar := ∃ y, z.core = some (.inr (.inl y)) ∧ y • issuerBase = issuer
  let zero := ∃ h m, z.core = some (.inr (.inr (h,m))) ∧
    Keyed.numerator B Y (point h) m = 0
  ![pair,conflict,date,scalar,zero]

/-- §VII.C, App. D, single union on the reporter experiment. -/
def bundled (p : Fin 5 → Prop) : Prop := ∃ i, p i

end
end CredProofs.Schemes.Residuals
