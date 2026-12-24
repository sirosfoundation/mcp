import CredProofs.Schemes.Registration.Ps
import CredProofs.Schemes.Registration.Bbs
import CredProofs.Schemes.Registration.Keyed

/-! §VII, App. C. Issued vector relations. See Evidence/Provenance.tsv for the source and changes. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Schemes.Relations
open CredProofs.Primitives
noncomputable section

variable {F G H D : Type} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup H] [Module F H]

/-- §VII, App. C, one Pedersen opening per selected slot. -/
def commitments {n k : Nat} (Y₀ Y₁ : G) (J : Fin k → Fin n)
    (m : Fin n → F) (ρ : Fin k → F) : Fin k → G :=
  fun i => m (J i) • Y₀ + ρ i • Y₁

/-- §VII, App. C, pull back a raw vector in the requested order. -/
def ordered {n k : Nat} {Raw : Type} (enc : Raw → F) (pos : Fin k → Fin n)
    (m : Fin n → Raw) : Fin k → F := fun i => enc (m (pos i))

end
end CredProofs.Schemes.Relations
