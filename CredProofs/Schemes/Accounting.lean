import CredProofs.Model.Partners
import CredProofs.Model.Interleaved
import CredProofs.Model.Entitled
import CredProofs.Schemes.Residuals
import CredProofs.Schemes.Allowances
import CredProofs.Schemes.Supply
import CredProofs.Schemes.Multiple
import CredProofs.Schemes.Provider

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
  ⟨b.direct,b.corrupt,b.reads,b.shows,p.growth⟩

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
  registration : Provider Key game.Issuer game.Row Out
  base : Service o
  admission : game.Issuer → base.Request → Bool
  issue : Key → base.Request → Law (Option base.Credential)
  showAt : Key → base.Request → base.Secret → base.Credential → base.Nonce →
    Table A W → Law (base.Notice × Table A W)
  row : base.Request → game.Row
  depth : Nat
  plan : game.Issuer → base.Strategy game.State depth
  port : Multiple.Port base (game.Nonce × game.Packet)
  controller : game.Issuer → Multiple.Program base port game.State depth
  judge : Key → (game.Nonce × game.Packet) → (Fin 4 → W) → Bool
  halted : game.State
  nonce : base.Nonce → game.Nonce
  strip : game.Packet → Bare
  released : base.Notice → Option Bare
  initial : game.Issuer → Law base.Request
  convert : game.Issuer → base.Request → base.Credential → Aux
  publicAux : game.Issuer → Aux
  ready : game.Issuer → base.Request → Law Bool
  notice : game.Issuer → Aux → base.Request → base.Nonce → Table A W →
    Law (base.Notice × Table A W)
  count : game.Issuer → base.Request → base.Nonce → Table A W → Nat
  report : game.Issuer → game.Nonce → game.Run → (Fin game.M → game.Attempt) → Option Out
  provider : Law (Receipt Key game.Row Out)

namespace Installation
variable {A W : Type} {o : Oracle A W} {game : Replay A W o} (x : Installation game)

/-- §VII.C–D, publication goes through the group image of the key. -/
def publish (k : x.Key) := x.registration.publish k

/-- §C.E, no secret input to either initial or convert. Only the challenger
    answers the single extra BBS signing query. -/
def auxiliary (p : Profile) (k : x.Key) : Law (Option (Option game.Row × x.Aux)) := do
  let pk := x.publish k
  if p = .bbs then
    let m ← x.initial pk
    let some sig ← x.issue k m | return none
    return some (some (x.row m),x.convert pk m sig)
  else return some (none,x.publicAux pk)

/-- §VII.C, the issuer and the wallet share one registration. -/
def service (k : x.Key) : Service o :=
  {x.base with admitted := x.admission (x.publish k), issue := x.issue k, display := x.showAt k}

/-- §V.D, a public refusal coin and one notice program at the public key.
    Only the BBS case uses an auxiliary sample. -/
def simulation (k : x.Key) (a : x.Aux) : (x.service k).Simulation :=
  ⟨x.ready (x.publish k),x.notice (x.publish k) a⟩

/-- §VII.C–D, a service with one credential per slot. Keyed direct calls
    are forwarded even on signer-side rejection. -/
def single (p : Profile) (b : Counts) (k : x.Key) (mode : Option (x.service k).Simulation) :
    (n : Nat) → (x.service k).Journal → (x.service k).Strategy game.State n →
      Law (Option game.State × (x.service k).Journal)
  | 0,j,strategy => (fun a => (some a,j)) <$> strategy
  | n+1,j,strategy => do
    let s := x.service k
    match ← strategy with
    | .inl a => return (some a,j)
    | .inr (action,next) =>
      let work := match action with
        | .direct q => if p.1 && j.direct < b.direct then do
            let (sig,t) ← s.sign {j with direct := j.direct+1} q
            pure (Service.Reply.signed (s := x.service k) sig,
              {t with entitled := if sig.isSome then t.entitled ++ [q] else t.entitled})
          else s.step (p.limits b) mode j action
        | _ => s.step (p.limits b) mode j action
      let (reply,t) ← work
      if t.stopped then return (none,t)
      else single p b k mode n t (next reply)

/-- §VII.D, the two runs share a single public program. The challenger
    performs typed verification, including all reads on rejection. -/
def run (p : Profile) (b : Counts) (k : x.Key) (mode : Option x.Aux) :
    Law ((Option game.State × x.base.Journal) × Nat) := do
  let s := x.service k
  if p = Profile.multiple then
    let live : Multiple.Access x.base := ⟨x.admission (x.publish k),x.issue k,x.showAt k⟩
    let sim : Option x.base.Simulation :=
      mode.map fun a => ⟨x.ready (x.publish k),x.notice (x.publish k) a⟩
    let (a,t) ← Multiple.execute x.base x.port live b (x.judge k) sim x.depth
      (Multiple.start x.base x.port) (x.controller (x.publish k))
    return ((a,t.journal),t.checks)
  else
    let (v,j) ← x.single p b k (mode.map (x.simulation k)) x.depth s.start (x.plan (x.publish k))
    return ((v,⟨j.cells,j.table,j.entitled,j.successes,j.trail,j.direct,j.corrupt,j.reads,
      j.displays,j.calls,j.stopped,j.visits,j.shown⟩),0)

/-- §VII.C, real pre-challenge program, starting empty. -/
def eager (p : Profile) (b : Counts) (k : x.Key) :=
  Prod.fst <$> x.run p b k none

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
  mean x.keys fun k => mean (x.eager p b k) fun z =>
    (z.2.visits.map fun v => x.price r k v.1 v.2.1 v.2.2).sum

/-- §C.E, only provider rows are available for the winning test. -/
def wins (w : Receipt x.Key game.Row x.Out) : Prop :=
  succeeds (x.registration.win w.key w.log) w.output

/-- §C.E, actual delayed signing program. First refusal halts and is charged.
    The report sees the public transcript and replay attempts, never the
    log, underlying issuer secret, or honest reservation contents. -/
def switched (p : Profile) (b : Counts) (sh : W → Law (List W)) :
    Law (Receipt x.Key game.Row x.Out) := do
  let k ← x.keys
  let some (old,a) ← x.auxiliary p k | return ⟨k,p.extraCall,0,[],none⟩
  let ((v,j),paid) ← x.run p b k (some a)
  let rows := old.toList ++ j.successes.map x.row
  let receipt := Receipt.mk k (p.extraCall + j.calls) paid rows
  if v.isNone then return receipt none
  let h := x.phase k v j.table j.entitled
  let z ← ({game with first := pure h} : Replay A W o).trials sh
  return receipt (x.report (x.publish k) z.1.1.2.1 z.1.2 z.2)

/-- §C.E, single public reporter plus real-prefix local tests. -/
def residual (e : game.Reader) (sh : W → Law (List W)) : Cost :=
  probability x.provider x.wins + probability (game.trials sh) e.localEvent

/-- §VII.D, decomposition on the same provider sample. -/
def event (i : Fin 5) (w : Receipt x.Key game.Row x.Out) : Prop :=
  succeeds (fun y => x.registration.tests w.key w.log y i) w.output

/-- §VII.D, pair, the two local terms and the two core terms. -/
def split : Cost :=
  let risk := fun i => probability x.provider (x.event i)
  risk 0 + (risk 1 + risk 2) + (risk 3 + risk 4)

/-- §VII.C–D, public signing and verification budgets, including failed attempts. -/
def bounded (p : Profile) (b : Counts) : Prop :=
  ∀ z, possible x.provider z → z.calls ≤ p.signing b ∧ z.checks ≤ p.checks b

end Installation
end
end CredProofs.Schemes
