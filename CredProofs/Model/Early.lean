import CredProofs.Model.Admission
import CredProofs.Foundations.Service

/-! §IV.C. A bounded client cannot inspect signing state or the successful log.
    The nonce is sampled only after the final answer. -/
namespace CredProofs.Model
open Primitives
variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L}

/-- §IV.C, early issuance, public verification and stateful signing. -/
structure Early (s : Installation f a) where
  State : Type
  Nonce : Type
  key : I → a.Key
  encode : (Fin L → c.Message) ≃ a.Record
  start : Law (I × State)
  permitted : I → (Fin L → c.Message) → Bool
  sign : State → (Fin L → c.Message) → Law (Option a.Credential × State)
  fresh : Law Nonce
  nonceOK : f.Request → Nonce → Prop

namespace Early
variable {s : Installation f a} (g : Early s)

/-- §IV.C, the complete encoded vector including undisclosed positions. -/
abbrev Vector (c : Commitment) (L : Nat) := Fin L → c.Message

/-- §IV.C, wallet state T may include earlier replies and coins. -/
structure Wallet (T : Type) (cap : Nat) where
  beginAt : I → Law (Client (Vector c L) (Option a.Credential) T cap)
  present : s.Parameters → I → T → g.Nonce → f.Request × s.Packet

/-- §IV.C, hidden issuer state and successful records in response order. -/
abbrev Secret := g.State × List (Vector c L)

/-- §IV.C, policy refusal costs a request. Signing refusal may also advance state. -/
def step (i : I) (d : g.Secret) (m : Vector c L) :
    Law (Option a.Credential × g.Secret) := do
  if g.permitted i m then
    let (answer,st) ← g.sign d.1 m
    return (answer,st,if answer.isSome then d.2 ++ [m] else d.2)
  else return (none,d)

variable {T : Type} {cap : Nat} (w : g.Wallet T cap)

/-- §IV.C, the only reader inputs beyond proof setup. -/
abbrev Tape (T : Type) := I × T × g.Nonce

/-- §IV.C, retain the successful log privately even when T omits signing replies. -/
def earlyRun : Law (g.Tape T × List (Vector c L)) := do
  let (i,st) ← g.start
  let (t,d) ← interact (g.step i) cap (st,[]) (w.beginAt i)
  return ((i,t,← g.fresh),d.2)

/-- §IV.C, public-key and wallet marginal of the actual run. -/
def marginal : Law (g.Tape T) := Prod.fst <$> g.earlyRun w

/-- §IV.C, the public key in the statement is fixed by the issuer. -/
def writer : s.Writer (g.Tape T) := fun h t =>
  let z := w.present h t.1 t.2.1 t.2.2
  ((t.1,z.1),z.2)

/-- §IV.C, an extractor with private wallet state and no signing secret or log. -/
abbrev Extract (T : Type) := (s.openedTrial g.key).Reader (g.Tape T)

/-- §IV.C, unfiltered original with proof setup, tape, private log and return. -/
def run (e : g.Extract T) :
    Law (s.Parameters × g.Tape T × List (Vector c L) × Option (Installation.Evidence f a)) := do
  let h ← s.setup
  let (t,log) ← g.earlyRun w
  return (h,t,log,← e h t)

/-- §IV.C, nonce and public verification of precisely that submission. -/
def accepted (h : s.Parameters) (t : g.Tape T) : Prop :=
  let z := g.writer w h t
  g.nonceOK z.1.2 t.2.2 ∧ s.verify (g.key t.1) h z.1 z.2

/-- §IV.C, eq:issuance. Here matching means equality of every coordinate. -/
def recovered (h : s.Parameters) (t : g.Tape T) (log : List (Vector c L))
    (r : Installation.Evidence f a) : Prop :=
  let z := g.writer w h t
  Installation.opens (g.key t.1) h.1 z.1 z.2.1 r ∧ r.1.messages ∈ log

/-- §IV.C, eq:issuance. The original event needs no extractor output. -/
noncomputable def unsupported : Cost :=
  probability (do return (← s.setup, ← g.earlyRun w)) fun z =>
    let packet := g.writer w z.1 z.2.1
    g.accepted w z.1 z.2.1 ∧ ¬ ∃ row ∈ z.2.2.map g.encode,
      Installation.explains (a := a) (g.key z.2.1.1) z.1.1 row packet.1 packet.2.1

/-- §IV.C, eq:issuance. Score the actual reader on the same invocation. -/
noncomputable def miss (e : g.Extract T) : Cost :=
  probability (g.run w e) fun z =>
    g.accepted w z.1 z.2.1 ∧ ¬ succeeds (g.recovered w z.1 z.2.1 z.2.2.1) z.2.2.2

/-- §IV.C, a public signing client with its own post-signing continuation. -/
structure Forger (T : Type) (cap : Nat) where
  start : I → Law (Client (Vector c L) (Option a.Credential) T cap)
  finish : I → T → Law (Option (Vector c L × a.Credential))

/-- §IV.C, projection of recovered evidence uses neither a log nor an issuer secret. -/
def forward (e : g.Extract T) : Forger (c := c) (a := a) T cap where
  start := w.beginAt
  finish i t := do
    let h ← s.setup
    let n ← g.fresh
    return (← e h (i,t,n)).map fun r => (r.1.messages,r.1.credential)

/-- §IV.C, every valid unlogged vector counts, irrespective of issue policy. -/
noncomputable def forge (b : Forger (c := c) (a := a) T cap) : Cost :=
  probability (do
    let (i,st) ← g.start
    let (t,d) ← interact (g.step i) cap (st,[]) (b.start i)
    return (i,d.2,← b.finish i t)) fun z =>
      succeeds (fun y => a.auth (g.key z.1) y.1 y.2 ∧ y.1 ∉ z.2.1) z.2.2

end Early
end CredProofs.Model
