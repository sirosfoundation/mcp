import CredProofs.Model.Run
import CredProofs.Primitives.Oracle

/-! §VII.A, App. E. Partial transfer for DATE and the ordered pseudonym. See Evidence/Provenance.tsv for the source and changes. App. E (privacy), annexes/privacy.tex. -/
namespace CredProofs.Schemes.Visible
open CredProofs.Primitives
noncomputable section

open CredProofs.Model
variable {A W G P D R B K N Digest : Type}

/-- §VII.A, App. E, the retained conditional experiment, before PS reconstruction. -/
structure Atom (G D R W : Type) where
  commitments : Fin 2 → G
  date : D × W
  pm : R

/-- §VII.A, App. E, issuer-specific pair only in the BBS comparison. -/
def linked {F : Type} [Zero G] [SMul F G] (x : F) (pair : G × G) : Prop :=
  pair.1 ≠ 0 ∧ pair.2 = x • pair.1

/-- §VII.A, App. E, stop on prior contact without changing the prior map. -/
def install [DecidableEq A] (t : Table A W) (p : P) (cells : List (A × W)) :
    Option P × Table A W :=
  if cells.any (fun z => (t z.1).isSome) then (none,t)
  else (some p,cells.foldl (fun u z => Function.update u z.1 (some z.2)) t)

/-- §VII.A, App. E, call the digest on the new issuer and the actual commitments. -/
def rebuild [DecidableEq A] (pk : K) (nonce : N) (t : Table A W)
    (digest : K → N → (Fin 2 → G) → Digest)
    (extend : K → N → Digest → Atom G D R W → Law (P × List (A × W)))
    (front : Option (Atom G D R W)) : Law (Option P × Table A W) := do
  match front with
  | none => return (none,t)
  | some a =>
    let d := digest pk nonce a.commitments
    let (p,cells) ← extend pk nonce d a
    return install t p cells

/-- §VII.A, App. E, both tables, packet, and optional verification. -/
def visible (verify : P → Table A W → Law (Bool × Table A W))
    (x : Option P × Table A W) : Law (Report P (Table A W)) := do
  match x.1 with
  | none => return refusal x.2
  | some p =>
    let (b,u) ← verify p x.2
    return ⟨some p,x.2,some b,u⟩

end
end CredProofs.Schemes.Visible
