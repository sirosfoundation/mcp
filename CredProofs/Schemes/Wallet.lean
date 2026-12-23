import CredProofs.Schemes.Pseudonym
import CredProofs.Schemes.Relations

/-! §VII.A–B, Appendix B. Single attempt with observable failures. See Evidence/Provenance.tsv for the source and changes. -/
namespace CredProofs.Schemes.Wallet
open CredProofs.Primitives
noncomputable section

variable {A W M Sig N P K D G : Type}

/-- §VII.A–B, Appendix B, Single attempt with observable failures · View. -/
structure View (A W M Sig N P : Type) where
  rows : List (M × Sig)
  nonce : Option N
  packet : Option P
  decision : Option Bool
  beforeVerify : Table A W
  final : Table A W

/-- §VII.A–B, Appendix B, retain one attempted issuance, one display and both tables. -/
def one (start : Table A W) (m : M) (sign : M → Law (Option Sig)) (nonce : Law N)
    (wallet : M → Sig → N → Table A W → Law (Option P × Table A W))
    (verify : N → P → Table A W → Law (Bool × Table A W)) :
    Law (View A W M Sig N P) := do
  match ← sign m with
  | none => return ⟨[],none,none,none,start,start⟩
  | some s =>
    let n ← nonce
    let (p,u) ← wallet m s n start
    match p with
    | none => return ⟨[(m,s)],some n,none,none,u,u⟩
    | some a =>
      let (b,v) ← verify n a u
      return ⟨[(m,s)],some n,some a,some b,u,v⟩

/-- §VII.A–B, Appendix B, a logged valid credential and a released accepted packet. -/
def success (m : M) (valid : M → Sig → Prop) (v : View A W M Sig N P) : Prop :=
  (∃ s, v.rows = [(m,s)] ∧ valid m s) ∧ v.nonce.isSome ∧ v.packet.isSome ∧
  v.decision = some true

/-- §VII.A–B, Appendix B, recompute the digest from the issued context, nonce and commitments. -/
def rangeFront {F : Type} [Field F] [AddCommGroup G] [Module F G] (g h : G)
    (issuer : K) (hash : K → N → (Fin 2 → G) → D)
    (m : Fin 6 → F) (n : N) (ρ : Fin 2 → F) :=
  let c := Relations.commitments g h ![(1 : Fin 6),2] m ρ
  (m 0,c,hash issuer n c,n,(c 0, (0 : Nat), (40176 : Nat)))

/-- §VII.A–B, Appendix B, consume the ordered read list using the same lazy table. -/
def visit (o : Oracle A W) (u : Table A W) : List A → Law (List W × Table A W)
  | [] => pure ([],u)
  | a :: xs => do
    let (w,t) ← o.step u a
    let (ws,v) ← visit o t xs
    return (w :: ws,v)

end
end CredProofs.Schemes.Wallet
