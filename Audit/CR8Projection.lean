import CredProofs.Schemes.HonestCores

namespace CredProofs.Schemes.Honest
noncomputable section
variable {F G N D : Type} [Field F] [AddCommGroup G] [Module F G]
    {pm : Bool} (u : Request F G N D pm) (d : Coins F N) (m : Fin 6 → Nat)

def matched [DecidableEq F] [DecidableEq G] (I H B : G) (Y : Fin 6 → G)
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
    let (a,b,D₀) := Randomization.points num sig i j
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

theorem projection_check [DecidableEq F] [DecidableEq G] (I H B : G) (Y : Fin 6 → G)
    (x holder : Fˣ) :
    matched u d m I H B Y x holder = keyed u d m I H B Y x holder := rfl
end
end CredProofs.Schemes.Honest

#print axioms CredProofs.Schemes.Honest.projection_check
