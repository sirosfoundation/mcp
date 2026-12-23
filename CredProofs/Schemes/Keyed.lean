import CredProofs.Primitives.Oracle

/-! §VII.C, S20. Typed keyed extension, after enrollment policy. See Evidence/Provenance.tsv for the source and changes. -/
namespace CredProofs.Schemes.Keyed
open CredProofs.Primitives
noncomputable section

variable {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G]
    [DecidableEq G] [Module F G]

/-- §VII.C, S20, a fresh nonzero holder scalar, paired with its entire vector. -/
def enroll (units : Law Fˣ) (H : G) (m : Fin 6 → F) :
    Law ((G × (Fin 6 → F)) × F) := do
  let h ← units
  return (((h : F) • H,m),(h : F))

/-- §VII.C, S20, holder point and all six message contributions. -/
def numerator (B : G) (Y : Fin 6 → G) (P : G) (m : Fin 6 → F) : G :=
  B + P + ∑ j, m j • Y j

/-- §VII.C, S20, one admitted signing request, before any presentation attempt. -/
def issue (field : Law F) (B : G) (Y : Fin 6 → G) (x : F)
    (P : G) (m : Fin 6 → F) :
    Law (Option (G × F)) := do
  let e ← field
  let z := numerator B Y P m
  if z == 0 || x + e == 0 then return none
  return some ((x+e)⁻¹ • z,e)

/-- §VII.C, S20, the public success coin of the delayed signer. -/
def readyCoin (field : Law F) : Law Bool :=
  (fun e => decide (e ≠ 0)) <$> field

/-- §VII.C, S20, Typed keyed extension, after enrollment policy · sameSubject. -/
def sameSubject (H : G) (rows : List (G × (Fin 6 → F))) (h : F) (m : Fin 6 → F) : Prop :=
  (h • H,m) ∈ rows

/-- §VII.C, S20, validity points and blinded holder key on the overlapping layout. -/
def points (B H g b : G) (Y : Fin 6 → G) (tag : G) (e h : F)
    (m : Fin 6 → F) (r₁ r₂ : Fˣ) (shift : F) (ρ : Fin 2 → F) :=
  let A := ((r₁ : F) * (r₂ : F)) • tag
  let D := (r₂ : F) • numerator B Y (h • H) m
  let J := ![(1 : Fin 6),2]
  (A, (-e) • A + (r₁ : F) • D, D, (h+shift) • H,
    fun i => m (J i) • g + ρ i • b)

/-- §VII.C, S20, add the scalar challenge times the witness to a fresh mask. -/
def response {V : Type} [AddCommGroup V] [Module F V] (mask secret : V) (c : F) :=
  (c,mask + c • secret)

/-- §VII.C, S20, Typed keyed extension, after enrollment policy · transcripts. -/
def transcripts (m : Fin 6 → F) (e h : F) (r₁ r₂ : Fˣ) (shift : F)
    (ρ : Fin 2 → F) (holderMask : F)
    (mask : F × F × F × F × (Fin 6 → F) × (Fin 2 → F))
    (holderChallenge validityChallenge : F) :=
  (response holderMask (h+shift) holderChallenge,
   response mask (e,(r₁ : F),(r₂ : F)⁻¹,shift,m,ρ) validityChallenge)

end
end CredProofs.Schemes.Keyed
