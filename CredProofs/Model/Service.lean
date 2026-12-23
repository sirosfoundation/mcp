import CredProofs.Primitives.Oracle

/-! §V.D, interleaved calls before the final nonce. A live slot has a
    request, a private holder secret, and an eager credential or a delayed
    signing obligation. Only a first successful release creates entitlement. -/
namespace CredProofs.Model
open Primitives
variable {A W : Type} {o : Oracle A W}

/-- §V.D, finite service budgets (s,c,q_ro,k) and per-show table growth. -/
structure Limits where
  direct : Nat
  corrupt : Nat
  reads : Nat
  displays : Nat
  growth : Nat

/-- §V.D, fix issuer configuration and permitted public auxiliary input once.
    A Request includes any public point required to identify its holder. -/
structure Service (o : Oracle A W) where
  slots : Nat
  Input : Type
  Request : Type
  Secret : Type
  Credential : Type
  Nonce : Type
  Notice : Type
  enroll : Input → Law (Request × Secret)
  admitted : Request → Bool
  issue : Request → Law (Option Credential)
  display : Request → Secret → Credential → Nonce → Table A W →
    Law (Notice × Table A W)

namespace Service
variable (s : Service o)

/-- §V.D, five kinds of pre-challenge action. -/
def Action := s.Request ⊕ (Fin s.slots × s.Input) ⊕ (Fin s.slots × s.Nonce) ⊕ A ⊕ Fin s.slots

/-- §V.D, controller output only. A refusal notice is distinct from unavailability. -/
def Reply := Option s.Credential ⊕ (s.Request × Bool) ⊕ s.Notice ⊕ W ⊕
  (s.Secret × s.Credential) ⊕ Unit

/-- §V.D, two empty states (unused and consumed), live and disclosed. -/
def Slot := Bool ⊕ (s.Request × s.Secret × Option s.Credential) ⊕ (s.Secret × s.Credential)

section Alternatives
variable {s : Service o}

/-- §V.D, direct issuance. -/
def Action.direct (q : s.Request) : s.Action := .inl q
/-- §V.D, honest enrollment. -/
def Action.reserve (i : Fin s.slots) (m : s.Input) : s.Action := .inr (.inl (i,m))
/-- §V.D, honest display. -/
def Action.display (i : Fin s.slots) (n : s.Nonce) : s.Action := .inr (.inr (.inl (i,n)))
/-- §V.D, direct oracle read. -/
def Action.read (a : A) : s.Action := .inr (.inr (.inr (.inl a)))
/-- §V.D, first or repeated corruption. -/
def Action.corrupt (i : Fin s.slots) : s.Action := .inr (.inr (.inr (.inr i)))
/-- §V.D, public signer response. -/
def Reply.signed (a : Option s.Credential) : s.Reply := .inl a
/-- §V.D, public enrollment notice. -/
def Reply.enrolled (q : s.Request) (ready : Bool) : s.Reply := .inr (.inl (q,ready))
/-- §V.D, observable display including an actual refusal. -/
def Reply.shown (x : s.Notice) : s.Reply := .inr (.inr (.inl x))
/-- §V.D, answer at the requested address. -/
def Reply.answer (w : W) : s.Reply := .inr (.inr (.inr (.inl w)))
/-- §V.D, credentials and any holder secret disclosed together. -/
def Reply.released (x : s.Secret) (a : s.Credential) : s.Reply :=
  .inr (.inr (.inr (.inr (.inl (x,a)))))
/-- §V.D, unavailable or exhausted. -/
def Reply.unavailable : s.Reply := .inr (.inr (.inr (.inr (.inr ()))))
/-- §V.D, an index still available for enrollment. -/
def Slot.unused : s.Slot := .inl false
/-- §V.D, a consumed index that will never be released. -/
def Slot.failed : s.Slot := .inl true
/-- §V.D, live credential or a delayed signing obligation. -/
def Slot.live (q : s.Request) (x : s.Secret) (a : Option s.Credential) : s.Slot :=
  .inr (.inl (q,x,a))
/-- §V.D, credential cached for repeated corruption. -/
def Slot.disclosed (x : s.Secret) (a : s.Credential) : s.Slot := .inr (.inr (x,a))

attribute [match_pattern] Action.direct Action.reserve Action.display Action.read Action.corrupt
  Slot.unused Slot.failed Slot.live Slot.disclosed

end Alternatives

/-- §V.D, public algorithms receive no private slot contents. -/
structure Simulation where
  ready : s.Request → Law Bool
  notice : s.Request → s.Nonce → Table A W → Law (s.Notice × Table A W)

/-- §V.D, successful challenger calls in chronological order, for audit only. -/
structure Journal where
  cells : Fin s.slots → s.Slot
  table : Table A W
  entitled : List s.Request
  successes : List s.Request
  trail : List s.Nonce
  direct : Nat
  corrupt : Nat
  reads : Nat
  displays : Nat
  calls : Nat
  stopped : Bool
  visits : List (s.Request × s.Nonce × Table A W)
  shown : List s.Notice

/-- §V.D, zero balances used and the empty table. -/
def start : s.Journal :=
  ⟨fun _ => .unused,fun _ => none,[],[],[],0,0,0,0,0,false,[],[]⟩

/-- §V.D, history visible to the adaptive strategy. -/
abbrev Strategy (X : Type) (depth : Nat) := Law (Client s.Action s.Reply X depth)

/-- §V.D, log one actual successful signing query, retaining duplicates. -/
def sign (j : s.Journal) (q : s.Request) : Law (Option s.Credential × s.Journal) := do
  let y ← s.issue q
  return (y,{j with calls := j.calls+1, successes := if y.isSome then j.successes ++ [q] else j.successes})

/-- §V.D, reserve permanently before drawing a refusal or a successful reply. -/
def reserve (mode : Option s.Simulation) (j : s.Journal) (i : Fin s.slots)
    (m : s.Input) : Law (s.Reply × s.Journal) := do
  let .unused := j.cells i | return (.unavailable,j)
  let (q,x) ← s.enroll m
  let failed := {j with cells := Function.update j.cells i .failed}
  if !s.admitted q then return (.enrolled q false,failed)
  match mode with
  | none =>
    let (a,t) ← s.sign j q
    let z : s.Slot := match a with
      | none => Slot.failed
      | some v => Slot.live q x (some v)
    return (.enrolled q a.isSome,{t with cells := Function.update t.cells i z})
  | some sim =>
    if ← sim.ready q then
      return (.enrolled q true,{j with cells := Function.update j.cells i (.live q x none)})
    else return (.enrolled q false,failed)

/-- §V.D, promote one row on first release. Lazy refusal halts immediately. -/
def release (b : Limits) (j : s.Journal) (i : Fin s.slots) :
    Law (s.Reply × s.Journal) := do
  match j.cells i with
  | .disclosed x a => return (.released x a,j)
  | .live q x pending =>
    if j.corrupt ≥ b.corrupt then return (.unavailable,j)
    let (y,t) ← match pending with
      | some a => pure (some a,j)
      | none => s.sign j q
    let some a := y | return (.unavailable,{t with stopped := true})
    return (.released x a,{t with cells := Function.update t.cells i (.disclosed x a), corrupt := t.corrupt+1, entitled := t.entitled ++ [q]})
  | _ => return (.unavailable,j)

/-- §V.D, actual calls, including failed attempts. A display nonce is always recorded. -/
def step (b : Limits) (mode : Option s.Simulation) (j : s.Journal)
    (action : s.Action) : Law (s.Reply × s.Journal) := do
  match action with
  | .direct q =>
    if j.direct ≥ b.direct then return (.unavailable,j)
    let paid := {j with direct := j.direct+1}
    if !s.admitted q then return (.signed none,paid)
    let (y,t) ← s.sign paid q
    return (.signed y,{t with entitled := if y.isSome then t.entitled ++ [q] else t.entitled})
  | .reserve i m => s.reserve mode j i m
  | .read a =>
    if j.reads ≥ b.reads then return (.unavailable,j)
    let (w,t) ← o.step j.table a
    return (.answer w,{j with table := t,reads := j.reads+1})
  | .corrupt i => s.release b j i
  | .display i n =>
    let saved := {j with trail := j.trail ++ [n]}
    if j.displays ≥ b.displays then return (.unavailable,saved)
    let paid := {saved with displays := j.displays+1}
    let .live q x a := j.cells i | return (.unavailable,paid)
    let notice := match mode,a with
      | none,some sig => some (s.display q x sig n j.table)
      | some sim,_ => some (sim.notice q n j.table)
      | _,_ => none
    let some draw := notice | return (.unavailable,paid)
    let (y,t) ← draw
    return (.shown y,{paid with table := t, visits := j.visits ++ [(q,n,j.table)], shown := j.shown ++ [y]})

end Service
end CredProofs.Model
