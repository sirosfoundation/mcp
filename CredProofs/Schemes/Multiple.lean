import CredProofs.Schemes.Roster
import CredProofs.Schemes.Allowances
import CredProofs.Model.Interleaved

/-! §VII.C and App. D.E. Finite, adaptive, typed multi-holder service.
    Only the challenger interprets Sign and OVerify. The controller does
    not receive a journal, an issuer scalar or the verification replies. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Schemes.Multiple
open Model Primitives
variable {A W : Type} {o : Oracle A W} (s : Service o)

/-- §VII.C, parameters of the public interface fixed before registration. -/
structure Port (Q : Type) where
  holders : Nat
  Point : Type
  fresh : Law s.Secret
  point : s.Secret → Point
  bindRow : Point → s.Input → s.Request
  address : Q → Fin 4 → A

variable {Q X : Type} (p : Port s Q)

/-- §VII.C, one entry per holder and per credential index. The bit
    remembers spent enrollment slots, including rejected requests. -/
structure State where
  journal : s.Journal
  accounts : Fin p.holders → Roster.Account s.slots s.Secret (s.Request × Option s.Credential)
  used : Fin p.holders → Fin s.slots → Bool
  checks : Nat

/-- App. D.E, no preloaded records or table. -/
def start : State s p :=
  ⟨s.start,fun _ => ⟨none,none,fun _ => none⟩,fun _ _ => false,0⟩

/-- §VII.C, shared-holder actions. Registration precedes vector selection. -/
inductive Move where
  | direct (q : s.Request)
  | register (u : Fin p.holders)
  | enroll (u : Fin p.holders) (i : Fin s.slots) (m : s.Input)
  | display (u : Fin p.holders) (i : Fin s.slots) (n : s.Nonce)
  | read (a : A)
  | corrupt (u : Fin p.holders)
  | verify (q : Q)

/-- §VII.C, controller receives a bit only from a funded OVerify. -/
inductive Answer where
  | signed (sig : Option s.Credential)
  | registered (point : p.Point)
  | enrolled (ready : Bool)
  | shown (z : s.Notice)
  | word (w : W)
  | released (h : s.Secret) (xs : Roster.Bundle s.slots (s.Request × s.Credential))
  | verified (b : Bool)
  | unavailable

/-- App. D.E, only the interpreter receives the provisioned challenger. -/
structure Access where
  allowed : s.Request → Bool
  sign : s.Request → Law (Option s.Credential)
  display : s.Request → s.Secret → s.Credential → s.Nonce → Table A W →
    Law (s.Notice × Table A W)

/-- §VII.C, charge every forwarded request and log every success. -/
def call (live : Access s) (j : s.Journal) (q : s.Request) :
    Law (Option s.Credential × s.Journal) := do
  let y ← live.sign q
  return (y,{j with calls := j.calls+1,successes := if y.isSome then j.successes ++ [q] else j.successes})

/-- App. D.E, materialize pending signatures in index order. Nothing is
    released on a failed signing call, and no later calls are made. -/
def fill (live : Access s) (j : s.Journal) :
    Roster.Bundle s.slots (s.Request × Option s.Credential) →
    Law (Option (Roster.Bundle s.slots (s.Request × s.Credential)) × s.Journal)
  | [] => pure (some [],j)
  | (i,q,a)::xs => do
    let (result,j') ← match a with
      | some y => pure (some y,j)
      | none => call s live j q
    let some y := result | return (none,{j' with stopped := true})
    let (rest,j'') ← fill live j' xs
    return (rest.map (fun v => (i,q,y)::v),j'')

/-- §VII.C, a first successful release uses the entire credential budget
    required by this holder. Repeats use the cache and add no rows. -/
def release (live : Access s) (b : Counts) (z : State s p) (u : Fin p.holders) :
    Law (Answer s p × State s p) := do
  let a := z.accounts u
  let j := z.journal
  let (out,next,_,_) := Roster.drain a (b.corrupt - j.corrupt)
  let some (h,stored) := out | return (.unavailable,z)
  let (bundle,j') ← fill s live j stored.reverse
  let some ys := bundle | return (.unavailable,{z with journal := j'})
  if a.cached.isSome then return (.released h ys.reverse,z)
  let cache := ys.reverse.map fun y => (y.1,y.2.1,some y.2.2)
  let account := {next with cached := some cache}
  let paid := {j' with corrupt := j'.corrupt + ys.length, entitled := j'.entitled ++ ys.map (fun y => y.2.1)}
  return (.released h ys.reverse,{z with journal := paid,accounts := Function.update z.accounts u account})

/-- §VII.C, the two modes differ only in reservation and display and
    in the time at which hidden credential signatures are requested. -/
def step (live : Access s) (b : Counts) (judge : Q → (Fin 4 → W) → Bool) (sim : Option s.Simulation)
    (z : State s p) (a : Move s p) : Law (Answer s p × State s p) := do
  let j := z.journal
  match a with
  | .verify q =>
    let (ans,t,_) ← Roster.verify o p.address judge q j.table (b.verify-z.checks)
    let some bit := ans | return (.unavailable,z)
    return (.verified bit,{z with journal := {j with table := t},checks := z.checks+1})
  | .direct q =>
    if j.direct ≥ b.direct then return (.unavailable,z)
    let (sig,j') ← call s live {j with direct := j.direct+1} q
    let paid := {j' with entitled := if sig.isSome then j'.entitled ++ [q] else j'.entitled}
    return (.signed sig,{z with journal := paid})
  | .register u =>
    let a := z.accounts u
    if let some h := a.key then return (.registered (p.point h),z)
    let (point,v) ← Roster.register p.fresh p.point a
    let some y := point | return (.unavailable,z)
    return (.registered y,{z with accounts := Function.update z.accounts u v})
  | .enroll u i m =>
    let a := z.accounts u
    let some h := Roster.available a | return (.unavailable,z)
    if z.used u i then return (.unavailable,z)
    let begun := {z with used := Function.update z.used u (Function.update (z.used u) i true)}
    let q := p.bindRow (p.point h) m
    if !live.allowed q then return (.enrolled false,begun)
    let (ok,sig,j') ← match sim with
      | some model => (fun ok => (ok,none,j)) <$> model.ready q
      | none => do
        let (y,t) ← call s live j q
        pure (y.isSome,y,t)
    if !ok then return (.enrolled false,{begun with journal := j'})
    let v := {a with live := Function.update a.live i (some (q,sig))}
    return (.enrolled true,{begun with journal := j',accounts := Function.update z.accounts u v})
  | .read a =>
    if j.reads ≥ b.reads then return (.unavailable,z)
    let (w,t) ← o.step j.table a
    return (.word w,{z with journal := {j with table := t,reads := j.reads+1}})
  | .corrupt u => release s p live b z u
  | .display u i n =>
    let saved := {j with trail := j.trail ++ [n]}
    if j.displays ≥ b.shows then return (.unavailable,{z with journal := saved})
    let paid := {saved with displays := j.displays+1}
    let a := z.accounts u
    let some h := Roster.available a | return (.unavailable,{z with journal := paid})
    let some (q,y) := a.live i | return (.unavailable,{z with journal := paid})
    let draw := match sim,y with
      | some model,_ => some (model.notice q n j.table)
      | none,some sig => some (live.display q h sig n j.table)
      | none,none => none
    let some work := draw | return (.unavailable,{z with journal := paid})
    let (v,t) ← work
    let done := {paid with table := t,visits := j.visits ++ [(q,n,j.table)],shown := j.shown ++ [v]}
    return (.shown v,{z with journal := done})

/-- App. D.E, the adaptive program has only the typed response alphabet. -/
abbrev Program (X : Type) (n : Nat) := Law (Client (Move s p) (Answer s p) X n)

/-- App. D.E, all replies, failures and calls refer to this run. -/
def execute (live : Access s) (b : Counts) (judge : Q → (Fin 4 → W) → Bool) (sim : Option s.Simulation) :
    (n : Nat) → State s p → Program s p X n → Law (Option X × State s p)
  | 0,z,program => (fun x => (some x,z)) <$> program
  | n+1,z,program => do
    match ← program with
    | .inl x => return (some x,z)
    | .inr (a,k) =>
      let (reply,y) ← step s p live b judge sim z a
      if y.journal.stopped then return (none,y)
      else execute live b judge sim n y (k reply)

end CredProofs.Schemes.Multiple
