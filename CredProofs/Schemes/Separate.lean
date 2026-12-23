import CredProofs.Schemes.Wallet

/-! §VII.B, Appendix B. Disjoint presentation. See Evidence/Provenance.tsv for the source and changes. -/
namespace CredProofs.Schemes.Separate
open CredProofs.Primitives
noncomputable section

variable {A W F G N D P : Type} [Field F] [AddCommGroup G] [Module F G]

/-- §VII.B, Appendix B, three distinct positions in coefficient order. -/
def front (g h : G) (digest : N → (Fin 3 → G) → D) (n : N) (m : Fin 6 → F)
    (ρ : Fin 3 → F) :=
  let C := Relations.commitments g h ![(1 : Fin 6),2,3] m ρ
  (m 0,Pseudonym.project C 0 ![1,2],digest n C,n)

/-- §VII.B, Appendix B, blinded holder and commitment guards. -/
def keyedReady (C : Fin 3 → G) (blind : G) : Prop := blind ≠ 0 ∧ ∀ i, C i ≠ 0

/-- §VII.B, Appendix B, the BBS prefix runs before the last mask check. PS checks first. -/
def attempt [DecidableEq G] (o : Oracle A W) (t : Table A W)
    (pre : Law (Option (List A))) (late : Bool) (prefixOK : List W → Bool)
    (masks : Law (Pseudonym.Open F)) (g h scope : G) (z : F)
    (next : Pseudonym.Open F → A) (answer : Pseudonym.Open F → List W → W → P) :
    Law (Option P × Table A W) := do
  match ← pre with
  | none => return (none,t)
  | some keys =>
    let (a,u) ← if late then Wallet.visit o t keys else pure ([],t)
    let m ← masks
    if late && !prefixOK a then return (none,u)
    if (Pseudonym.image g h scope z m).2 = 0 then return (none,u)
    let (b,v) ← if late then pure (a,u) else Wallet.visit o t keys
    let (c,last) ← o.step v (next m)
    return (some (answer m b c),last)

end
end CredProofs.Schemes.Separate
