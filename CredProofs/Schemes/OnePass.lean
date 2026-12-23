import CredProofs.Primitives.Oracle

/-! §VII.C, App. D. Keyed prior-table merge. See Evidence/Provenance.tsv for the source and changes. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Schemes.OnePass
open CredProofs.Primitives
noncomputable section

variable {A W P : Type}

/-- §VII.C, App. D, three prefix answers followed by an optional pseudonym. -/
structure Attempt (A W P : Type) where
  first : Option (Fin 3 → A × W)
  last : Option ((A × W) × P)

/-- §VII.C, App. D, suppress on contact and retain successful prefix writes on late refusal. -/
def restore [DecidableEq A] (t : Table A W) (d : Attempt A W P) :
    Option P × Table A W :=
  match d.first with
  | none => (none,t)
  | some qs =>
    if (List.finRange 3).any (fun i => (t (qs i).1).isSome) then (none,t)
    else
      let u := (List.finRange 3).foldl
        (fun tab i => Function.update tab (qs i).1 (some (qs i).2)) t
      match d.last with
      | none => (none,u)
      | some ((a,w),p) =>
        if (u a).isSome then (none,u) else (some p,Function.update u a (some w))

/-- §VII.C, App. D, a successful reconstruction includes the verdict and both tables. -/
def simulate [DecidableEq A] (emptyDraw : Law (Attempt A W P)) (t : Table A W) :
    Law ((Option P × Option Bool) × Table A W × Table A W) := do
  let (p,u) := restore t (← emptyDraw)
  return ((p,p.map (fun _ => true)),u,u)

/-- §VII.C, App. D, the last address is the pseudonym address. -/
def join {PM : Type} (q : Fin 3 → A × W) (last : Option ((PM × W) × P)) :
    Attempt (PM ⊕ A) W P :=
  ⟨some (fun i => (.inr (q i).1,(q i).2)),
    last.map (fun x => ((.inl x.1.1,x.1.2),x.2))⟩

/-- §VII.C, App. D, empty-table public program, one attempt. -/
def emptyDraw {Prefix PM Front : Type}
    (points : Law Front) (enabled : Front → Bool)
    (prefixSim : Front → Law (Prefix × (Fin 3 → A × W)))
    (lastSim : Front → Prefix → Law (Option ((PM × W) × P))) :
    Law (Attempt (PM ⊕ A) W P) := do
  let f ← points
  if !enabled f then return ⟨none,none⟩
  let (p,q) ← prefixSim f
  return join q (← lastSim f p)

/-- §VII.C, incidences are on the attempted addresses, including a
    three-read prefix whose pseudonym later refuses. -/
def asks (q : Attempt A W P) (a : A) : Prop :=
  (∃ first, q.first = some first ∧ ∃ i, (first i).1 = a) ∨
    (∃ w packet, q.last = some ((a,w),packet))

/-- §VII.C, a live prior reply is never overwritten. -/
def contact (table : Table A W) (q : Attempt A W P) : Prop :=
  ∃ a, (table a).isSome ∧ asks q a

end
end CredProofs.Schemes.OnePass
