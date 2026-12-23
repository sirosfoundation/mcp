import CredProofs.Model.Partners
import CredProofs.Model.Interleaved
import CredProofs.Model.Entitled
import CredProofs.Schemes.Residuals
import CredProofs.Schemes.Allowances
import CredProofs.Schemes.Supply
import CredProofs.Schemes.Roster

/-! §VII.C–D, Appendix C. The controller acts on a sampled registration.
    The public signing experiment is compared at the service boundary,
    before the replay continuation. No comparison of loss events is input. -/
namespace CredProofs.Schemes
open Model Primitives
noncomputable section

/-- §C.E, per freshly disclosed credential. PS never refuses admitted signing. -/
def Profile.lazyRate (p : Profile) (r : Nat) : Cost :=
  match p with
  | .ps => 0
  | .bbs => 2 / r
  | .keyed | .multiple => 1 / r

/-- §C.E, the extra BBS signature is requested once before Phase 1. -/
def Profile.extraCall (p : Profile) : Nat :=
  match p with
  | .bbs => 1
  | _ => 0

/-- §VII.C–D, expanded calls. Four table reads for each allowed verification
    are included in the multiple-credential row only. -/
def Profile.limits (p : Profile) (b : Counts) : Limits :=
  ⟨b.direct,b.corrupt,p.prior b,b.shows,p.growth⟩

/-- §VII.D, chronological signing rows, call counts and the single report.
    The provider scores at the actual key, which need not be public. -/
structure Receipt (Key Row Out : Type) where
  key : Key
  calls : Nat
  checks : Nat
  log : List Row
  output : Option Out

/-- §VII.C–D, one public strategy chosen before sampling. The key type is
    the admissible key space, e.g. seven nonzero coordinates for PS.
    The compiler must realize the public call and audit laws separately
    for each profile, including atomic roster releases and verification. -/
structure Installation {A W : Type} {o : Oracle A W} (game : Replay A W o) where
  Key : Type
  Aux : Type
  Bare : Type
  Out : Type
  keys : Law Key
  publish : Key → game.Issuer
  base : Service o
  admission : game.Issuer → base.Request → Bool
  issue : Key → base.Request → Law (Option base.Credential)
  showAt : Key → base.Request → base.Secret → base.Credential → base.Nonce →
    Table A W → Law (base.Notice × Table A W)
  row : base.Request → game.Row
  depth : Nat
  plan : game.Issuer → base.Strategy game.State depth
  halted : game.State
  nonce : base.Nonce → game.Nonce
  strip : game.Packet → Bare
  released : base.Notice → Option Bare
  auxiliary : Key → Law (Option Aux)
  publicAux : game.Issuer → Aux
  oldest : Aux → Option game.Row
  ready : game.Issuer → base.Request → Law Bool
  notice : game.Issuer → Aux → base.Request → base.Nonce → Table A W →
    Law (base.Notice × Table A W)
  count : game.Issuer → base.Request → base.Nonce → Table A W → Nat
  checkCount : Option game.State → Nat → Nat
  report : game.Issuer → game.Nonce → game.Run → (Fin game.M → game.Attempt) → Option Out
  candidate : Out → Option game.Row
  win : Key → List game.Row → Out → Prop
  provider : Law (Receipt Key game.Row Out)

namespace Installation
variable {A W : Type} {o : Oracle A W} {game : Replay A W o} (x : Installation game)

/-- §VII.C, the issuer and the wallet share one registration. -/
def service (k : x.Key) : Service o :=
  {x.base with admitted := x.admission (x.publish k), issue := x.issue k, display := x.showAt k}

/-- §V.D, a public refusal coin and one notice program at the public key.
    Only the BBS case uses an auxiliary sample. -/
def simulation (k : x.Key) (a : x.Aux) : (x.service k).Simulation :=
  ⟨x.ready (x.publish k),x.notice (x.publish k) a⟩

/-- §VII.C, real pre-challenge program, starting empty. -/
def eager (p : Profile) (b : Counts) (k : x.Key) :=
  let s := x.service k
  s.execute (p.limits b) none x.depth s.start (x.plan (x.publish k))

/-- §VII.C, post-nonce state after erasing all private service data.
    The entitled log belongs to the scorer alone. -/
def phase (k : x.Key) (v : Option game.State) (t : Table A W)
    (log : List x.base.Request) : Phase A W game.Issuer game.State game.Row :=
  ⟨x.publish k,v.getD x.halted,t,log.map x.row⟩

/-- §VII.C, both private histories belong to the same real run. -/
def prior (p : Profile) (b : Counts) := do
  let k ← x.keys
  let (v,j) ← x.eager p b k
  return (x.phase k v j.table j.entitled,j.trail.map x.nonce,j.shown.filterMap x.released)

/-- §VII.C, draw after the actual prefix. Keep every failure. -/
def freshUnsupported (p : Profile) (b : Counts) : Cost :=
  probability (X := (game.Context × game.Run) × List game.Nonce × List x.Bare) (do
    let (h,l) ← x.prior p b
    let z ← ({game with first := pure h} : Replay A W o).original
    return (z,l)) fun z =>
      Entitled.freshList z.2.1 z.2.2 z.1.1.2.1 (x.strip z.1.2.1) ∧
      game.accepts z.1.1 z.1.2 ∧ ¬ ∃ e, game.explainsOriginal z.1.1 z.1.2 e

/-- §C.E, price the relevant cover before sampling a blinding. -/
def price (r : Nat) (k : x.Key) (q : x.base.Request) (n : x.base.Nonce)
    (t : Table A W) : Cost := (x.count (x.publish k) q n t : Cost)/r

/-- §VII.C, expected sum on the eager path with the sampled issuer. -/
def exposure (p : Profile) (b : Counts) (r : Nat) : Cost :=
  mean x.keys (fun k => (x.service k).charge (p.limits b) (x.plan (x.publish k)) (x.price r k))

/-- §C.E, only provider rows are available for the winning test. -/
def wins (w : Receipt x.Key game.Row x.Out) : Prop :=
  succeeds (x.win w.key w.log) w.output

/-- §C.E, actual delayed signing program. First refusal halts and is charged.
    The report sees the public transcript and replay attempts, never the
    log, underlying issuer secret, or honest reservation contents. -/
def switched (p : Profile) (b : Counts) (sh : W → Law (List W)) :
    Law (Receipt x.Key game.Row x.Out) := do
  let k ← x.keys
  let some a ← x.auxiliary k | return ⟨k,p.extraCall,0,[],none⟩
  let s := x.service k
  let (v,j) ← s.execute (p.limits b) (some (x.simulation k a))
    x.depth s.start (x.plan (x.publish k))
  let rows := (x.oldest a).toList ++ j.successes.map x.row
  let receipt := Receipt.mk k (p.extraCall + j.calls) (x.checkCount v j.reads) rows
  if v.isNone then return receipt none
  let h := x.phase k v j.table j.entitled
  let z ← ({game with first := pure h} : Replay A W o).trials sh
  return receipt (x.report (x.publish k) z.1.1.2.1 z.1.2 z.2)

/-- §C.E, single public reporter plus real-prefix local tests. -/
def residual (e : game.Reader) (sh : W → Law (List W)) : Cost :=
  probability x.provider x.wins + probability (game.trials sh) e.localEvent

/-- §VII.C–D, public signing and verification budgets, including failed attempts. -/
def bounded (p : Profile) (b : Counts) : Prop :=
  ∀ z, possible x.provider z → z.calls ≤ p.signing b ∧ z.checks ≤ p.checks b

end Installation
end
end CredProofs.Schemes
