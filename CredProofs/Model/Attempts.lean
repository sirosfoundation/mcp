import CredProofs.Model.Service

/-! §VII.C, S14. Private history for one-slot experiments. See Evidence/Provenance.tsv for the source and changes. -/
namespace CredProofs.Model.Attempts
open CredProofs.Primitives
noncomputable section

open CredProofs.Model
variable {A W P : Type} {o : Oracle A W} (s : Service o)

/-- §VII.C, S14, Private history for one-slot experiments · Audit. -/
abbrev Audit (Packet : Type) := s.Journal × List Packet

/-- §VII.C, S14, apply either the direct gate or signer-side admission. -/
def attempt (b : Limits) (atSigner : Bool) (ready : s.Request → s.Secret → Bool)
    (j : s.Journal) (a : s.Action) : Law (s.Reply × s.Journal) := do
  match a with
  | .direct q =>
    if !atSigner then return ← s.step b none j a
    if j.direct ≥ b.direct then return (.unavailable,j)
    let (r,t) ← s.sign {j with direct := j.direct+1} q
    return (.signed r,{t with entitled := if r.isSome then t.entitled ++ [q] else t.entitled})
  | .reserve i m =>
    let .unused := j.cells i | return (.unavailable,j)
    let (q,x) ← s.enroll m
    if !(s.admitted q && ready q x) then
      return (.enrolled q false,{j with cells := Function.update j.cells i .failed})
    let (r,t) ← s.sign j q
    let cell : s.Slot := match r with
      | none => .failed
      | some sig => .live q x (some sig)
    return (.enrolled q r.isSome,{t with cells := Function.update t.cells i cell})
  | _ => return ← s.step b none j a

/-- §VII.C, S14, project one public reply, keeping the audit private. -/
def observeStep (b : Limits) (atSigner : Bool) (ready : s.Request → s.Secret → Bool)
    (bare : s.Notice → Option P) (u : Audit s P) (a : s.Action) :
    Law (s.Reply × Audit s P) := do
  let (r,j) ← attempt s b atSigner ready u.1 a
  let saved := match r with
    | .inr (.inr (.inl y)) => u.2 ++ (bare y).toList
    | _ => u.2
  return (r,j,saved)

/-- §VII.C, S14, private nonce and bare-packet audit of the actual service. -/
def play {X : Type} {d : Nat} (b : Limits) (atSigner : Bool)
    (ready : s.Request → s.Secret → Bool) (bare : s.Notice → Option P)
    (strategy : s.Strategy X d) : Law (X × Audit s P) :=
  interact (observeStep s b atSigner ready bare) d (s.start,[]) strategy

/-- §VII.C, S14, exclude every attempted nonce and every released bare packet. -/
def fresh (u : Audit s P) (n : s.Nonce) (p : P) : Prop :=
  n ∉ u.1.trail ∧ p ∉ u.2

/-- §VII.C, S14, only approved public data enter display simulation. -/
def simulation {Public : Type} (reveal : s.Request → Public)
    (grant : s.Request → Law Bool)
    (showAt : Public → s.Nonce → Table A W → Law (s.Notice × Table A W)) :
    s.Simulation where
  ready := grant
  notice := fun m => showAt (reveal m)

/-- §VII.C, S14, enroll by a public refusal coin and sign lazily on first corruption. -/
def delayedStep (b : Limits) (atSigner : Bool) (ready : s.Request → s.Secret → Bool)
    (sim : s.Simulation) (j : s.Journal) (a : s.Action) : Law (s.Reply × s.Journal) := do
  match a with
  | .direct _ => attempt s b atSigner ready j a
  | .reserve i m =>
    let .unused := j.cells i | return (.unavailable,j)
    let (q,x) ← s.enroll m
    let bad := {j with cells := Function.update j.cells i .failed}
    if !(s.admitted q && ready q x) then return (.enrolled q false,bad)
    if ← sim.ready q then
      return (.enrolled q true,{j with cells := Function.update j.cells i (.live q x none)})
    return (.enrolled q false,bad)
  | _ => s.step b (some sim) j a

/-- §VII.C, S14, a failed lazy signing call halts the public client. -/
def comparison {X : Type} (b : Limits) (atSigner : Bool)
    (ready : s.Request → s.Secret → Bool) (sim : s.Simulation) :
    (d : Nat) → s.Journal → s.Strategy X d → Law (Option X × s.Journal)
  | 0,j,p => (fun x => (some x,j)) <$> p
  | d+1,j,p => do
    match ← p with
    | .inl x => return (some x,j)
    | .inr (a,k) =>
      let (reply,u) ← delayedStep s b atSigner ready sim j a
      if u.stopped then return (none,u)
      comparison b atSigner ready sim d u (k reply)

end
end CredProofs.Model.Attempts
