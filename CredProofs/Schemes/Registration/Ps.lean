import CredProofs.Schemes.Provider
import CredProofs.Schemes.PS

/-! §VII.B–C, App. D.E. Concrete PS operations for tab:three-cores. -/
namespace CredProofs.Schemes
noncomputable section
namespace Relations
variable {F G H D : Type} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup H] [Module F H]

/-- §VII, App. C, public issuer vector, sharing the second-group generator. -/
def psKey (g : H) (sk : F × (Fin 6 → F)) : H × (Fin 6 → H) :=
  (sk.1 • g,fun i => sk.2 i • g)

/-- §VII, App. C, pairing check with nonidentity first point. -/
def psCheck (pair : G → H → D) (g : H) (pk : H × (Fin 6 → H))
    (m : Fin 6 → F) (sig : G × G) : Prop :=
  sig.1 ≠ 0 ∧ pair sig.1 (pk.1 + ∑ j, m j • pk.2 j) = pair sig.2 g

end Relations

/-- §VII.B–C. Key image, real signing, admission conditions and all scores. -/
def Provider.ps {K I Row Out : Type} {F G H D : Type} [Field F] [Fintype F] [Fintype Fˣ]
      [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]
      (sk : K → Fˣ × (Fin 6 → Fˣ)) (units : Law Fˣ) (g : G) (h : H) (pair : G → H → D)
      (publicKey : H × (Fin 6 → H) → I) (vec : Row → Fin 6 → F)
      (read : Out → Row × (G × G)) :
    Provider K I Row Out (G × G) Unit where
  fits p :=
    p = .ps ∧ Function.Bijective sk ∧ uniform units ∧ g ≠ 0 ∧ h ≠ 0
  order :=
    Fintype.card F
  publish k :=
    publicKey (Relations.psKey h ((sk k).1.val,fun i => ((sk k).2 i).val))
  sign k m :=
    some <$> PS.issue units g ((sk k).1.val,fun i => ((sk k).2 i).val) (vec m)
  ready :=
    pure true
  auxiliary _ :=
    pure (some (none,()))
  supplied _ _ _ := True
  tests k log out :=
    let pk := Relations.psKey h ((sk k).1.val,fun i => ((sk k).2 i).val)
    let (m,sig) := read out
    ![Relations.psCheck pair h pk (vec m) sig ∧ vec m ∉ log.map vec,False,False,False,False]

/-- §VII.B–C, prop:after-shows. The concrete instance must meet the
    sample decomposition for every set of parameters. -/
def Provider.psDecomposes : Prop :=
  ∀ {K I Row Out : Type} {F G H D : Type} [Field F] [Fintype F] [Fintype Fˣ]
      [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]
      (sk : K → Fˣ × (Fin 6 → Fˣ)) (units : Law Fˣ) (g : G) (h : H) (pair : G → H → D)
      (publicKey : H × (Fin 6 → H) → I) (vec : Row → Fin 6 → F)
      (read : Out → Row × (G × G)),
    (Provider.ps sk units g h pair publicKey vec read).Decomposes

end
end CredProofs.Schemes
