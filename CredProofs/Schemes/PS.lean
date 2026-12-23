import CredProofs.Foundations.Independent

/-! §VII.B, S16. Pointcheval–Sanders with the stated nonzero issuer profile. See Evidence/Provenance.tsv for the source and changes. -/
namespace CredProofs.Schemes.PS
noncomputable section

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- §VII.B, S16, one nonzero coordinate for the issuer and one per signed position. -/
def key (unit : Law Fˣ) : Law (F × (Fin 6 → F)) := do
  let x ← unit
  let y ← independent 6 (X := fun _ => Fˣ) (fun _ => unit)
  return (x,fun i => (y i : F))

/-- §VII.B, S16, one admitted signing request, before any presentation attempt. -/
def issue (units : Law Fˣ) (base : G) (sk : F × (Fin 6 → F))
    (m : Fin 6 → F) : Law (G × G) := do
  let u ← units
  let a := (u : F) • base
  return (a,(sk.1 + ∑ j, m j * sk.2 j) • a)


/-- §VII.B, S16, randomize the first point and add a hidden scalar offset. -/
def blind (sig : G × G) (a : Fˣ) (z : F) : G × G :=
  ((a : F) • sig.1,(a : F) • (sig.2 + z • sig.1))

end
end CredProofs.Schemes.PS
