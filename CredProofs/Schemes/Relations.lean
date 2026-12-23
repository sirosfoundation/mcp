import CredProofs.Schemes.PS
import CredProofs.Schemes.BBS
import CredProofs.Schemes.Keyed

/-! §VII, Appendix B. Issued vector relations. See Evidence/Provenance.tsv for the source and changes. -/
namespace CredProofs.Schemes.Relations
open CredProofs.Primitives
noncomputable section

variable {F G H D : Type} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup H] [Module F H]

/-- §VII, Appendix B, Issued vector relations · messageBase. -/
def messageBase {n : Nat} (P Q : G) (Y : Fin n → G) (d : F) (m : Fin n → F) : G :=
  P + d • Q + ∑ i, m i • Y i

/-- §VII, Appendix B, public issuer vector, sharing the second-group generator. -/
def psKey (g : H) (sk : F × (Fin 6 → F)) : H × (Fin 6 → H) :=
  (sk.1 • g,fun i => sk.2 i • g)

/-- §VII, Appendix B, pairing check with nonidentity first point. -/
def psCheck (pair : G → H → D) (g : H) (pk : H × (Fin 6 → H))
    (m : Fin 6 → F) (sig : G × G) : Prop :=
  sig.1 ≠ 0 ∧ pair sig.1 (pk.1 + ∑ j, m j • pk.2 j) = pair sig.2 g

/-- §VII, Appendix B, draft-15 pairing relation with a nonidentity signature. -/
def bbsCheck (pair : G → H → D) (g pk : H) (base : (Fin 6 → F) → G)
    (m : Fin 6 → F) (sig : G × F) : Prop :=
  sig.1 ≠ 0 ∧ pair sig.1 (pk + sig.2 • g) = pair (base m) g

/-- §VII, Appendix B, Issued vector relations · sharpBases. -/
def sharpBases (issuerBase holderBase : G) : Prop := issuerBase ≠ holderBase

/-- §VII, Appendix B, Issued vector relations · sharpCheck. -/
def sharpCheck (issuerBase issuer A B : G) (x : F) : Prop :=
  issuerBase ≠ 0 ∧ issuer ≠ 0 ∧
  issuer = x • issuerBase ∧ B = x • A

/-- §VII, Appendix B, one Pedersen opening per selected slot. -/
def commitments {n k : Nat} (Y₀ Y₁ : G) (J : Fin k → Fin n)
    (m : Fin n → F) (ρ : Fin k → F) : Fin k → G :=
  fun i => m (J i) • Y₀ + ρ i • Y₁

/-- §VII, Appendix B, pull back a raw vector in the requested order. -/
def ordered {n k : Nat} {Raw : Type} (enc : Raw → F) (pos : Fin k → Fin n)
    (m : Fin n → Raw) : Fin k → F := fun i => enc (m (pos i))

/-- §VII, Appendix B, Issued vector relations · bbsKey. -/
def bbsKey (base : H) (x : Fˣ) := (x : F) • base

/-- §VII, Appendix B, Issued vector relations · sharpKey. -/
def sharpKey (base : G) (x : Fˣ) := (x : F) • base

/-- §VII, Appendix B, Issued vector relations · drawPS. -/
def drawPS (unit : Law Fˣ) (ps : H) := psKey ps <$> PS.key unit

/-- §VII, Appendix B, Issued vector relations · drawBbs. -/
def drawBbs (unit : Law Fˣ) (g : H) := bbsKey g <$> unit

/-- §VII, Appendix B, Issued vector relations · drawSharp. -/
def drawSharp (unit : Law Fˣ) (issuer : G) := sharpKey issuer <$> unit

end
end CredProofs.Schemes.Relations
