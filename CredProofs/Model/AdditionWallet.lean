import CredProofs.Model.AdditionRecovery

/-! §IV.C,E. Direct transfer from recovery in an earlier issuance experiment.
Only terminal wallet states are enlarged. The signing policy, replies and
private scoring log belong to the same early-issuance experiment. -/
namespace CredProofs.Model.Addition
open Primitives Installation

/-- §IV.C, attach independent data to a terminal state at the original call cap. -/
def carry {Q R T X : Type} (x : X) : (n : Nat) → Client Q R T n → Client Q R (X × T) n
  | 0, t => (x,t)
  | _+1, .inl t => .inl (x,t)
  | n+1, .inr (q,k) => .inr (q,fun y => carry x n <$> k y)

variable {c : Commitment} {L N : Nat} {f : Family c L N}
  {I : Type} {a : Authentication c.Message I L}
  {s : Installation f a} (d : Addition f) (g : Early s)

/-- §IV.E, same issuer and nonce law. Check the nonce on the retained request. -/
def issued : Early (d.install s) where
  Nonce := g.Nonce
  key := g.key
  encode := g.encode
  permitted := g.permitted
  fresh := g.fresh
  nonceOK q := g.nonceOK (d.prior q)

variable {T : Type} {cap : Nat} (w : (d.issued g).Wallet T cap)

/-- §IV.E, the old wallet saves an independent parameter without using it to sign.
    Only the presentation step uses it, after issuance has closed. -/
def projectWallet : g.Wallet (d.system.Parameter × T) cap where
  beginAt i := do
    let x ← d.system.setup
    return carry x cap (← w.beginAt i)
  present h i t n :=
    let z := w.present (d.expand s h t.1) i t.2 n
    ((d.keepSubmission s ((i,z.1),z.2)).1.2,(d.keepSubmission s ((i,z.1),z.2)).2)

/-- §IV.E, rearrange the reader's saved data. No signing state or log is supplied. -/
def liftOld (e : g.Extract (d.system.Parameter × T)) : d.Old s g.key ((d.issued g).Tape T) :=
  fun h v => e h (v.2.1,(v.1,v.2.2.1),v.2.2.2)

/-- §IV.E, score the old reader on the same invocation, retaining the complete log
    in the observation used by the proof only. -/
def projectedRun (e : g.Extract (d.system.Parameter × T)) :
    Law (s.Parameters × g.Tape (d.system.Parameter × T) × List (Fin L → c.Message) ×
      s.Submission × Option (Evidence f a)) := do
  let h ← (d.install s).setup
  let (t,log) ← (d.issued g).earlyRun w
  let z := d.keepSubmission s ((d.issued g).writer w h t)
  let k := d.keepSetup s h
  let v := (t.1,(h.2.2 0,t.2.1),t.2.2)
  return (k,v,log,z,← e k v)

/-- §IV.E, admission for the projection of this wallet and the two derived programs.
    The binding experiment must admit the actual marginal sampler at this budget. -/
def issueClosed (e : g.Extract (d.system.Parameter × T))
    (added : d.star.Rules) (binding : c.Client → Prop)
    (permit : (d.issued g).Extract T → Prop) : Prop :=
  let v := (d.issued g).marginal w
  let p := (d.issued g).writer w
  let extra := d.right s g.key
  added.writer _ (extra.tape v) (extra.writer p) ∧
  ∀ r : d.New s ((d.issued g).Tape T), added.reader _ (extra.tape v) (extra.writer p) r →
    permit (d.reader s g.key (d.liftOld g e) r) ∧
    binding (d.client s g.key v p (d.liftOld g e) r)

end CredProofs.Model.Addition
