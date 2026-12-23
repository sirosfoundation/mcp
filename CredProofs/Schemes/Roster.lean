import CredProofs.Primitives.Oracle

/-! §VII.C, S21. Multi-credential holder service. See Evidence/Provenance.tsv for the source and changes. -/
namespace CredProofs.Schemes.Roster
open CredProofs.Primitives
noncomputable section

variable {H Sig : Type} {n : Nat}
/-- §VII.C, S21, Multi-credential holder service · Bundle. -/
abbrev Bundle (n : Nat) (Sig : Type) := List (Fin n × Sig)

/-- §VII.C, S21, Multi-credential holder service · Account. -/
structure Account (n : Nat) (H Sig : Type) where
  key : Option H
  cached : Option (Bundle n Sig)
  live : Fin n → Option Sig

/-- §VII.C, S21, cached reads are free. The first release is atomic even on an empty roster. -/
def drain (a : Account n H Sig) (credit : Nat) :
    Option (H × Bundle n Sig) × Account n H Sig × Nat × List (Fin n) :=
  match a.key with
  | none => (none,a,credit,[])
  | some h =>
    match a.cached with
    | some rs => (some (h,rs),a,credit,[])
    | none =>
      let xs := (List.finRange n).filterMap fun i => (a.live i).map (fun r => (i,r))
      if xs.length > credit then (none,a,credit,[])
      else (some (h,xs.reverse),{a with cached := some xs.reverse, live := fun _ => none},
            credit-xs.length,xs.map Prod.fst)

/-- §VII.C, S21, four charged reads precede the decision, also on rejection. -/
def verify {A W Q : Type} (o : Oracle A W) (addr : Q → Fin 4 → A)
    (judge : Q → (Fin 4 → W) → Bool) (q : Q) (t : Table A W) (left : Nat) :
    Law (Option Bool × Table A W × Nat) := do
  if left = 0 then return (none,t,0)
  let (a,t₁) ← o.step t (addr q 0)
  let (b,t₂) ← o.step t₁ (addr q 1)
  let (c,t₃) ← o.step t₂ (addr q 2)
  let (d,t₄) ← o.step t₃ (addr q 3)
  return (some (judge q ![a,b,c,d]),t₄,left-1)

/-- §VII.C, S21, the key h_id is sampled at most once per holder. -/
def register {G : Type} (unit : Law H) (publish : H → G) (a : Account n H Sig) :
    Law (Option G × Account n H Sig) := do
  if a.key.isSome then return (none,a)
  let x ← unit
  return (some (publish x),{a with key := some x})

/-- §VII.C, S21, corruption disables the live account. -/
def available (a : Account n H Sig) :=
  if a.cached.isSome then none else a.key

end
end CredProofs.Schemes.Roster
