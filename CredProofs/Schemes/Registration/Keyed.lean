import CredProofs.Schemes.Provider
import CredProofs.Schemes.Residuals

/-! §VII.B–C, App. D.E. Concrete keyed BBS# operations for tab:three-cores. -/
namespace CredProofs.Schemes
noncomputable section
namespace Relations
variable {F G H D : Type} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup H] [Module F H]

/-- §VII, App. C, Issued vector relations · sharpBases. -/
def sharpBases (issuerBase holderBase : G) : Prop := issuerBase ≠ holderBase

/-- §VII, App. C, Issued vector relations · sharpCheck. -/
def sharpCheck (issuerBase issuer A B : G) (x : F) : Prop :=
  issuerBase ≠ 0 ∧ issuer ≠ 0 ∧
  issuer = x • issuerBase ∧ B = x • A

/-- §VII, App. C, Issued vector relations · sharpKey. -/
def sharpKey (base : G) (x : Fˣ) := (x : F) • base

end Relations

/-- §VII.B–C. Key image, real signing, admission conditions and all scores. -/
def Provider.sharp {K I Row Out : Type} {F G : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G]
      [DecidableEq G] [Module F G] (sk : K → Fˣ) (field : Law F)
      (issuerBase holderBase B : G) (Y : Fin 6 → G) (g b : G)
      (publicKey : G → I) (row : Row → G × (Fin 6 → F)) (read : Out → Residuals.Returned F G) :
    Provider K I Row Out (G × F) Unit where
  fits p :=
    (p = .keyed ∨ p = .multiple) ∧ Function.Bijective sk ∧ uniform field ∧
      issuerBase ≠ holderBase ∧ issuerBase ≠ 0 ∧ holderBase ≠ 0 ∧ b ≠ 0 ∧ Function.Injective row
  order :=
    Fintype.card F
  publish k :=
    publicKey (Relations.sharpKey issuerBase (sk k))
  sign k m :=
    Keyed.issue field B Y (sk k).val (row m).1 (row m).2
  ready :=
    Keyed.readyCoin field
  auxiliary _ :=
    pure (some (none,()))
  supplied _ _ _ := True
  tests k log out :=
    Residuals.tests issuerBase holderBase (Relations.sharpKey issuerBase (sk k)) B Y g b
      (sk k).val (log.map row) (read out)

/-- §VII.B–C, prop:after-shows. The concrete instance must meet the
    sample decomposition for every set of parameters. -/
def Provider.sharpDecomposes : Prop :=
  ∀ {K I Row Out : Type} {F G : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G]
      [DecidableEq G] [Module F G] (sk : K → Fˣ) (field : Law F)
      (issuerBase holderBase B : G) (Y : Fin 6 → G) (g b : G)
      (publicKey : G → I) (row : Row → G × (Fin 6 → F)) (read : Out → Residuals.Returned F G),
    (Provider.sharp sk field issuerBase holderBase B Y g b publicKey row read).Decomposes

end
end CredProofs.Schemes
