import CredProofs.Schemes.Wallet

/-! §VII.A, App. C. Disjoint presentation. See Evidence/Provenance.tsv for the source and changes. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Schemes.Separate
open CredProofs.Primitives
noncomputable section

variable {A W F G N D P : Type} [Field F] [AddCommGroup G] [Module F G]

/-- §VII.A, App. C, blinded holder and commitment guards. -/
def keyedReady {n : Nat} (C : Fin n → G) (blind : G) : Prop := blind ≠ 0 ∧ ∀ i, C i ≠ 0

end
end CredProofs.Schemes.Separate
