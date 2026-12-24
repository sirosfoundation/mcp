import CredProofs.Schemes.Relations
import CredProofs.Schemes.Supply

/-! Audit only. The previous registration and its projections below are
    the verbatim CR-7 text inside a separate namespace. None of the
    library imports this file. We compare only the old constructors. -/
namespace CredProofs.Schemes
noncomputable section

namespace Residuals
def bundled (p : Fin 5 → Prop) : Prop := ∃ i, p i
end Residuals

namespace Prior
/-- §VII.B–C. The last two indices restrict the service and auxiliary
    response types. The BBS domain is total on public keys by construction.
    The public row encoder need only round-trip the auxiliary support. -/
inductive Provider (K I Row Out : Type) : Type → Type → Type 1 where
  | ps {F G H D : Type} [Field F] [Fintype F] [Fintype Fˣ]
      [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]
      (sk : K → Fˣ × (Fin 6 → Fˣ)) (units : Law Fˣ) (g : G) (h : H) (pair : G → H → D)
      (publicKey : H × (Fin 6 → H) → I) (vec : Row → Fin 6 → F)
      (read : Out → Row × (G × G)) : Provider K I Row Out (G × G) Unit
  | bbs {F G H D : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G]
      [DecidableEq G] [Module F G] [AddCommGroup H] [Module F H]
      (sk : K → Fˣ) (field : Law F) (h : H) (pair : G → H → D)
      (P Q : G) (Y : Fin 6 → G) (domain : H → F) (publicKey : H → I)
      (vec : Row → Fin 6 → F) (pack : (Fin 6 → F) → Row)
      (read : Out → ((Row × (G × F)) ⊕ F ⊕ Row)) : Provider K I Row Out (G × F) (G × G)
  | sharp {F G : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G]
      [DecidableEq G] [Module F G] (sk : K → Fˣ) (field : Law F)
      (issuerBase holderBase B : G) (Y : Fin 6 → G) (g b : G)
      (publicKey : G → I) (row : Row → G × (Fin 6 → F)) (read : Out → Residuals.Returned F G) :
      Provider K I Row Out (G × F) Unit

namespace Provider
variable {K I Row Out Sig Aux : Type} (rule : Provider K I Row Out Sig Aux)

/-- §VII.B–C, a key law may be concentrated at a single nonzero key.
    Signing randomness remains uniform on the appropriate domain. -/
def fits (p : Profile) : Prop :=
  match Sig, Aux, rule with
  | _, _, @Provider.ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sk d g h _ _ _ _ =>
    p = .ps ∧ Function.Bijective sk ∧ uniform d ∧ g ≠ 0 ∧ h ≠ 0
  | _, _, @Provider.bbs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sk d h _ _ _ Y _ _ _ _ _ =>
    p = .bbs ∧ Function.Bijective sk ∧ uniform d ∧ h ≠ 0 ∧ Y 0 ≠ 0
  | _, _, @Provider.sharp _ _ _ _ _ _ _ _ _ _ _ _ sk d U H _ _ _ b _ row _ =>
    (p = .keyed ∨ p = .multiple) ∧ Function.Bijective sk ∧ uniform d ∧
      U ≠ H ∧ U ≠ 0 ∧ H ≠ 0 ∧ b ≠ 0 ∧ Function.Injective row

/-- §VII.B–C, scalar order used for signing, sampling and display costs. -/
def order : Nat :=
  match Sig, Aux, rule with
  | _, _, @Provider.ps _ _ _ _ F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Fintype.card F
  | _, _, @Provider.bbs _ _ _ _ F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Fintype.card F
  | _, _, @Provider.sharp _ _ _ _ F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Fintype.card F

/-- §VII.B–C, the sole key image available to the controller, simulator,
    post-nonce strategy and reporter. -/
def publish (k : K) : I :=
  match Sig, Aux, rule with
  | _, _, @Provider.ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sk _ _ h _ enc _ _ => enc (Relations.psKey h ((sk k).1.val,fun i => ((sk k).2 i).val))
  | _, _, @Provider.bbs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sk _ h _ _ _ _ _ enc _ _ _ => enc (Relations.bbsKey h (sk k))
  | _, _, @Provider.sharp _ _ _ _ _ _ _ _ _ _ _ _ sk _ U _ _ _ _ _ enc _ _ => enc (Relations.sharpKey U (sk k))

/-- §VII.B–C, a fresh invocation of the selected issuer on the recorded
    values. The public pairing parameters and keyed row parser also score
    the final report. -/
def sign (k : K) (m : Row) : Law (Option Sig) :=
  match Sig, Aux, rule with
  | _, _, @Provider.ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sk d g _ _ _ vec _ =>
    some <$> PS.issue d g ((sk k).1.val,fun i => ((sk k).2 i).val) (vec m)
  | _, _, @Provider.bbs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sk d h _ P Q Y domain _ vec _ _ =>
    let dom := domain (Relations.bbsKey h (sk k))
    BBS.draw d (Relations.messageBase P Q Y dom) (sk k).val (vec m)
  | _, _, @Provider.sharp _ _ _ _ _ _ _ _ _ _ _ _ sk d _ _ B Y _ _ _ row _ =>
    Keyed.issue d B Y (sk k).val (row m).1 (row m).2

/-- App. D.E, no secret input. BBS reserves two distinct field atoms for
    refusal. Keyed registration uses the public one-atom coin. -/
def ready : Law Bool :=
  match Sig, Aux, rule with
  | _, _, @Provider.ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => pure true
  | _, _, @Provider.bbs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d _ _ _ _ _ _ _ _ _ _ => (fun e => decide (e ≠ 0 ∧ e ≠ -1)) <$> d
  | _, _, @Provider.sharp _ _ _ _ _ _ _ _ _ _ _ _ _ d _ _ _ _ _ _ _ _ _ => Keyed.readyCoin d

/-- App. D.E, the extra row and its derived pair are confined to the provider.
    On a BBS refusal neither is released. Other profiles have no extra row. -/
def auxiliary (k : K) : Law (Option (Option Row × Aux)) :=
  match Sig, Aux, rule with
  | _, _, @Provider.ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => pure (some (none,()))
  | _, _, @Provider.sharp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => pure (some (none,()))
  | _, _, @Provider.bbs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sk d h _ P Q Y domain _ _ pack _ =>
    let dom := domain (Relations.bbsKey h (sk k))
    let a := BBS.supply d (Relations.messageBase P Q Y dom) (sk k).val
    (fun z => z.1.map (fun pair => (z.2.head?.map pack,pair))) <$> a.report (fun pair => pure pair)

/-- App. D.E, the sampler and signing law are those of the one-time linked
    sample. The installation checks admission and the actual encoding on
    its support. Coincidence is scored on the pre-switch candidate. -/
def supplied (k : K) (r : Nat) (admitted : Row → Prop) : Prop :=
  match Sig, Aux, rule with
  | _, _, @Provider.bbs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sk d h _ P Q Y domain _ vec pack read =>
    let dom := domain (Relations.bbsKey h (sk k))
    let a := BBS.supply d (Relations.messageBase P Q Y dom) (sk k).val
    a.eligible r ∧
    (∀ m, possible a.vector m → vec (pack m) = m ∧ admitted (pack m)) ∧
    ∀ out, probability a.vector (fun m =>
      BBS.coincidence m ((read out).getLeft?.map fun z => vec z.1)) ≤ (r : Cost)⁻¹
  | _, _, _ => True

/-- §VII.B–C, PS forgery, a BBS forgery or core exception, or the five keyed alternatives.
    Public freshness uses encoded-vector equality on successful rows. -/
def tests (k : K) (log : List Row) (out : Out) : Fin 5 → Prop :=
  match Sig, Aux, rule with
  | _, _, @Provider.ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sk _ _ h pair _ vec read =>
    let pk := Relations.psKey h ((sk k).1.val,fun i => ((sk k).2 i).val)
    let (m,sig) := read out
    ![Relations.psCheck pair h pk (vec m) sig ∧ vec m ∉ log.map vec,False,False,False,False]
  | _, _, @Provider.bbs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sk _ h pair P Q Y domain _ vec _ read =>
    let pk := Relations.bbsKey h (sk k)
    let num := Relations.messageBase P Q Y (domain pk)
    let score : Prop := match read out with
      | .inl (m,sig) => Relations.bbsCheck pair h pk num (vec m) sig ∧ vec m ∉ log.map vec
      | .inr (.inl e) => BBS.keyException (sk k).val e
      | .inr (.inr m) => BBS.generatorRelation num (vec m)
    ![score,False,False,False,False]
  | _, _, @Provider.sharp _ _ _ _ _ _ _ _ _ _ _ _ sk _ U H B Y g b _ row read =>
    Residuals.tests U H (Relations.sharpKey U (sk k)) B Y g b
      (sk k).val (log.map row) (read out)

/-- §VII.C, keyed scoring tests share a single report, key and ledger. -/
def win (k : K) (log : List Row) (out : Out) : Prop :=
  Residuals.bundled (rule.tests k log out)

end Provider
end Prior

theorem ps_agrees {K I Row Out : Type} {F G H D : Type} [Field F] [Fintype F] [Fintype Fˣ]
      [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]
      (sk : K → Fˣ × (Fin 6 → Fˣ)) (units : Law Fˣ) (g : G) (h : H) (pair : G → H → D)
      (publicKey : H × (Fin 6 → H) → I) (vec : Row → Fin 6 → F)
      (read : Out → Row × (G × G)) :
    let a := Prior.Provider.ps sk units g h pair publicKey vec read
    let b := Provider.ps sk units g h pair publicKey vec read
    (∀ p, a.fits p = b.fits p) ∧ a.order = b.order ∧
    (∀ k, a.publish k = b.publish k) ∧ (∀ k v, a.sign k v = b.sign k v) ∧
    a.ready = b.ready ∧ (∀ k, a.auxiliary k = b.auxiliary k) ∧
    (∀ k r g, a.supplied k r g = b.supplied k r g) ∧
    (∀ k l y, a.tests k l y = b.tests k l y) ∧
    (∀ k l y, a.win k l y = b.win k l y) :=
  ⟨fun _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl,
   fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem bbs_agrees {K I Row Out : Type} {F G H D : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G]
      [DecidableEq G] [Module F G] [AddCommGroup H] [Module F H]
      (sk : K → Fˣ) (field : Law F) (h : H) (pair : G → H → D)
      (P Q : G) (Y : Fin 6 → G) (domain : H → F) (publicKey : H → I)
      (vec : Row → Fin 6 → F) (pack : (Fin 6 → F) → Row)
      (read : Out → ((Row × (G × F)) ⊕ F ⊕ Row)) :
    let a := Prior.Provider.bbs sk field h pair P Q Y domain publicKey vec pack read
    let b := Provider.bbs sk field h pair P Q Y domain publicKey vec pack read
    (∀ p, a.fits p = b.fits p) ∧ a.order = b.order ∧
    (∀ k, a.publish k = b.publish k) ∧ (∀ k v, a.sign k v = b.sign k v) ∧
    a.ready = b.ready ∧ (∀ k, a.auxiliary k = b.auxiliary k) ∧
    (∀ k r g, a.supplied k r g = b.supplied k r g) ∧
    (∀ k l y, a.tests k l y = b.tests k l y) ∧
    (∀ k l y, a.win k l y = b.win k l y) :=
  ⟨fun _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl,
   fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem sharp_agrees {K I Row Out : Type} {F G : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G]
      [DecidableEq G] [Module F G] (sk : K → Fˣ) (field : Law F)
      (issuerBase holderBase B : G) (Y : Fin 6 → G) (g b : G)
      (publicKey : G → I) (row : Row → G × (Fin 6 → F)) (read : Out → Residuals.Returned F G) :
    let a := Prior.Provider.sharp sk field issuerBase holderBase B Y g b publicKey row read
    let b := Provider.sharp sk field issuerBase holderBase B Y g b publicKey row read
    (∀ p, a.fits p = b.fits p) ∧ a.order = b.order ∧
    (∀ k, a.publish k = b.publish k) ∧ (∀ k v, a.sign k v = b.sign k v) ∧
    a.ready = b.ready ∧ (∀ k, a.auxiliary k = b.auxiliary k) ∧
    (∀ k r g, a.supplied k r g = b.supplied k r g) ∧
    (∀ k l y, a.tests k l y = b.tests k l y) ∧
    (∀ k l y, a.win k l y = b.win k l y) :=
  ⟨fun _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl,
   fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end
end CredProofs.Schemes

#print axioms CredProofs.Schemes.ps_agrees
#print axioms CredProofs.Schemes.bbs_agrees
#print axioms CredProofs.Schemes.sharp_agrees
