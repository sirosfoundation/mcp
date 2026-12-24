import CredProofs.Schemes.Honest

/-! App. C. Success marginals for fresh tagged queries. Each proof
    uses its own mask and word. The first message on the wallet side
    is evaluated before the response, by setting the challenge to zero. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Schemes.Honest
noncomputable section
variable {F G H T N D : Type} [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup H] [Module F H] [AddCommGroup T] [Module F T]
    {pm : Bool} (u : Request F G N D pm) (d : Coins F N) (m : Fin 6 → Nat)

/-- App. C.B–C, PS signing, randomization and verifier. -/
def ps (e : G → H → T) (base : G) (bp : H) (key : Fˣ × (Fin 6 → Fˣ)) :=
  let v := encode F m
  let sk := (key.1.val,fun i => (key.2 i).val)
  let pk := Relations.psKey bp sk
  attempt m (some <$> PS.issue d.units base sk v) d.nonce fun sig n => do
    let ρ ← vector d.field (width pm)
    let f := u.front n v ρ
    let z ← d.field
    let (a,b) := PS.blind sig (← d.units) z
    let mask : PS.Response F (width pm) :=
      (← vector d.field 6,← d.field,← vector d.field (width pm))
    let response := fun c : F => mask + c • (v,z,ρ)
    let addr := fun c => PS.reconstruct e bp pk u.g u.h a b (fun i => (offset pm i).succ)
      f.disclosed f.commitments c (response c)
    let w ← word
    let y ← u.predicates d m n ρ
    return ⟨a ≠ 0 ∧ y.released,Relations.psCheck e bp pk v sig ∧ y.verified ∧
      PS.accepts decode a (decode (F := F) w) w ∧ addr (decode w) = addr 0⟩

/-- App. C.A, nonzero-response policy for this particular BBS profile. -/
def nonzero {n : Nat} (a : BBS.Response F n) : Prop :=
  a.1 ≠ 0 ∧ a.2.1 ≠ 0 ∧ a.2.2.1 ≠ 0 ∧
    (∀ i, a.2.2.2.1 i ≠ 0) ∧ (∀ i, a.2.2.2.2 i ≠ 0)

/-- App. C.B–C, fresh-exponent BBS. The signed point includes the domain and
    all six coordinates. Verifier reconstruction uses the disclosed part
    and precisely the five hidden responses. -/
def bbs [DecidableEq F] [DecidableEq G] (e : G → H → T) (bp : H)
    (key : Fˣ) (P Q : G) (Y : Fin 6 → G) (dom : F) :=
  let v := encode F m
  let M := Relations.messageBase P Q Y dom
  let pk := Relations.bbsKey bp key
  attempt m (BBS.draw d.field M key.val v) d.nonce fun sig n => do
    let ρ ← vector d.field (width pm)
    let f := u.front n v ρ
    let i ← d.units
    let j ← d.units
    let (a,b,t) := Randomization.points (M v) sig i j
    let mask : BBS.Response F (width pm) :=
      (← d.field,← d.field,← d.field,← vector d.field 5,← vector d.field (width pm))
    let respond := BBS.respond mask sig.2 i j (fun k => v k.succ) ρ
    let Md := P + dom • Q + f.disclosed • Y 0
    let addr := fun c => BBS.reconstruct u.g u.h Md (fun k => Y k.succ) (offset pm)
      f.commitments a b t c (respond c)
    let w ← word
    let c := decode (F := F) w
    let y ← u.predicates d m n ρ
    return ⟨a ≠ 0 ∧ b ≠ 0 ∧ t ≠ 0 ∧ (∀ k, f.commitments k ≠ 0) ∧
      c ≠ 0 ∧ nonzero (respond c) ∧ y.released,
      Relations.bbsCheck e bp pk M v sig ∧ y.verified ∧ addr c = addr 0 ∧
      BBS.checks decode w e pk bp a b t f.commitments c (respond c)⟩

/-- App. C.B, prepared holder before any optional pseudonym mask is tested. -/
def prepared {n : Nat} (field : Law F) (H g h : G) (key : Fˣ) (m : Fin n → F) : Law Prop := do
  let t ← field
  let ρ ← vector field n
  return (Separate.keyedReady (fun i => m i • g + ρ i • h) ((key.val+t) • H))

/-- App. C.B–C, keyed extension. The holder and validity responses share the
    same shift and credentials, but get separately sampled wide words. -/
def keyed [DecidableEq F] [DecidableEq G] (I H B : G) (Y : Fin 6 → G)
    (x holder : Fˣ) :=
  let v := encode F m
  let point := holder.val • H
  let num := Keyed.numerator B Y point v
  attempt m (Keyed.issue d.field B Y x.val point v) d.nonce fun sig n => do
    let ρ ← vector d.field (width pm)
    let f := u.front n v ρ
    let i ← d.units
    let j ← d.units
    let t ← d.field
    let z₀ := Randomization.points num sig i j
    let a := z₀.1
    let b := z₀.2.1
    let D₀ := z₀.2.2
    let R := (holder.val+t) • H
    let holderMask ← d.field
    let mask : Keyed.Response F (width pm) :=
      (← d.field,← d.field,← d.field,← d.field,← vector d.field 6,← vector d.field (width pm))
    let first := fun c : F => Keyed.holderFirst H R c (ScalarMask.response holderMask (holder.val+t) c).2
    let respond := fun c => ScalarMask.response mask (sig.2,i.val,j.val⁻¹,t,v,ρ) c
    let second := fun c => Keyed.reconstruct B H u.g u.h Y (fun k => (offset pm k).succ)
      a b D₀ R f.disclosed f.commitments c (respond c).2
    let p ← word
    let q ← word
    let y ← u.predicates d m n ρ
    return ⟨a ≠ 0 ∧ D₀ ≠ 0 ∧ Separate.keyedReady f.commitments R ∧ y.released,
      sig.1 ≠ 0 ∧ x.val + sig.2 ≠ 0 ∧ (x.val+sig.2) • sig.1 = num ∧
      y.verified ∧ first (decode p) = first 0 ∧ second (decode q) = second 0 ∧
      Keyed.coreChecks decode I H (Relations.sharpKey I x) a b D₀ R f.commitments
        x.val (decode p) (decode q) p q⟩

end
end CredProofs.Schemes.Honest
