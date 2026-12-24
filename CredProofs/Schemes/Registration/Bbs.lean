import CredProofs.Schemes.Provider
import CredProofs.Schemes.BbsSupply

/-! §VII.B–C, App. D.E. Concrete BBS operations for tab:three-cores. -/
namespace CredProofs.Schemes
noncomputable section
namespace Relations
variable {F G H D : Type} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup H] [Module F H]

/-- §VII, App. C, Issued vector relations · messageBase. -/
def messageBase {n : Nat} (P Q : G) (Y : Fin n → G) (d : F) (m : Fin n → F) : G :=
  P + d • Q + ∑ i, m i • Y i

/-- §VII, App. C, draft-15 pairing relation with a nonidentity signature. -/
def bbsCheck (pair : G → H → D) (g pk : H) (base : (Fin 6 → F) → G)
    (m : Fin 6 → F) (sig : G × F) : Prop :=
  sig.1 ≠ 0 ∧ pair sig.1 (pk + sig.2 • g) = pair (base m) g

/-- §VII, App. C, Issued vector relations · bbsKey. -/
def bbsKey (base : H) (x : Fˣ) := (x : F) • base

end Relations

/-- §VII.B–C. Key image, real signing, admission conditions and all scores. -/
def Provider.bbs {K I Row Out : Type} {F G H D : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G]
      [DecidableEq G] [Module F G] [AddCommGroup H] [Module F H]
      (sk : K → Fˣ) (field : Law F) (h : H) (pair : G → H → D)
      (P Q : G) (Y : Fin 6 → G) (domain : H → F) (publicKey : H → I)
      (vec : Row → Fin 6 → F) (pack : (Fin 6 → F) → Row)
      (read : Out → ((Row × (G × F)) ⊕ F ⊕ Row)) :
    Provider K I Row Out (G × F) (G × G) where
  fits p :=
    p = .bbs ∧ Function.Bijective sk ∧ uniform field ∧ h ≠ 0 ∧ Y 0 ≠ 0
  order :=
    Fintype.card F
  publish k :=
    publicKey (Relations.bbsKey h (sk k))
  sign k m :=
    let dom := domain (Relations.bbsKey h (sk k))
    BBS.draw field (Relations.messageBase P Q Y dom) (sk k).val (vec m)
  ready :=
    (fun e => decide (e ≠ 0 ∧ e ≠ -1)) <$> field
  auxiliary k :=
    let dom := domain (Relations.bbsKey h (sk k))
    let a := BBS.supply field (Relations.messageBase P Q Y dom) (sk k).val
    (fun z => z.1.map (fun pair => (z.2.head?.map pack,pair))) <$> a.report (fun pair => pure pair)
  supplied k r admitted :=
    let dom := domain (Relations.bbsKey h (sk k))
    let a := BBS.supply field (Relations.messageBase P Q Y dom) (sk k).val
    a.eligible r ∧
    (∀ m, possible a.vector m → vec (pack m) = m ∧ admitted (pack m)) ∧
    ∀ out, probability a.vector (fun m =>
      BBS.coincidence m ((read out).getLeft?.map fun z => vec z.1)) ≤ (r : Cost)⁻¹
  tests k log out :=
    let pk := Relations.bbsKey h (sk k)
    let num := Relations.messageBase P Q Y (domain pk)
    let score : Prop := match read out with
      | .inl (m,sig) => Relations.bbsCheck pair h pk num (vec m) sig ∧ vec m ∉ log.map vec
      | .inr (.inl e) => BBS.keyException (sk k).val e
      | .inr (.inr m) => BBS.generatorRelation num (vec m)
    ![score,False,False,False,False]

/-- §VII.B–C, prop:after-shows. The concrete instance must meet the
    sample decomposition for every set of parameters. -/
def Provider.bbsDecomposes : Prop :=
  ∀ {K I Row Out : Type} {F G H D : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G]
      [DecidableEq G] [Module F G] [AddCommGroup H] [Module F H]
      (sk : K → Fˣ) (field : Law F) (h : H) (pair : G → H → D)
      (P Q : G) (Y : Fin 6 → G) (domain : H → F) (publicKey : H → I)
      (vec : Row → Fin 6 → F) (pack : (Fin 6 → F) → Row)
      (read : Out → ((Row × (G × F)) ⊕ F ⊕ Row)),
    (Provider.bbs sk field h pair P Q Y domain publicKey vec pack read).Decomposes

end
end CredProofs.Schemes
