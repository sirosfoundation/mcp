import CredProofs.Schemes.Installation
import CredProofs.Schemes.Readers

/-! §VII.B–C, App. D. The four profiles share the implication.
    Each installation owes its own actual comparison experiment and reader. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Paper
open Model Schemes Primitives

/-- §VII.B–C, prop:after-shows, eq:interleaved-main, tab:three-cores.
    The same prefix law contains the sampled registration, service state,
    actual prior calls and successful entitled rows. Neither private log
    nor freshness exclusions are inputs to replay. -/
def Prop.afterShows : Prop :=
  ∀ {A W : Type} {o : Oracle A W} (game : Replay A W o)
    [Fintype W] [Fintype game.Nonce] (p : Profile) (b : Counts)
    (r width : Nat) (sh : W → Law (List W)) (e : game.Reader) (x : Installation game),
    x.registration.Decomposes →
    0 < r → r = x.registration.order → x.policy p b → x.supply p r → x.shows p b r →
    game.M = p.growth → game.q + game.M = b.post + p.extra →
    x.wiring p b width → game.faithful → Replay.randomOrder sh → game.resolves e sh →
    x.survives p b e sh → x.reporter p b sh →
    x.freshUnsupported p b ≤ game.unsupported ∧ game.unsupported ≤ game.miss e sh ∧
    game.miss e sh ≤ p.total b r (Fintype.card game.Nonce)
      ((width : Cost)/Fintype.card W) (x.residual e sh) (x.exposure p b r) ∧
    x.exposure p b r ≤ p.exposure b r ∧ x.bounded p b ∧
    mean (game.trials sh) game.executions ≤ (p.executions b : Cost) ∧
    (p.1 = true →
      (∀ w, x.wins w ↔ x.event 0 w ∨ x.event 1 w ∨ x.event 2 w ∨ x.event 3 w ∨ x.event 4 w) ∧
      x.residual e sh ≤ x.split ∧
      game.miss e sh ≤ p.total b r (Fintype.card game.Nonce)
        ((width : Cost)/Fintype.card W) x.split (x.exposure p b r)) ∧
    (p = Profile.ps → Fintype.card game.Nonce = 2^256 →
      game.miss e sh ≤ Profile.ps.total b r (2^256)
        ((width : Cost)/Fintype.card W) (x.residual e sh) (x.exposure .ps b r))

/-- App. D, DATE-only and disjoint profiles.
    The public experiments use M=2 or 3. Keyed experiments use M=3 or 4,
    with M charged collection reads, in addition to the M verifier reads. -/
def Recovery.entries : Prop :=
  ∀ {A W : Type} {o : Oracle A W} (game : Replay A W o)
    [Fintype W] [Fintype game.Nonce] (keyed pm : Bool)
    (u q width : Nat) (sh : W → Law (List W)) (e : game.Reader),
    game.M = 2 + keyed.toNat + pm.toNat →
    game.q = q + keyed.toNat * game.M →
    game.layout ⟨u,if keyed then 1 else game.M,1,width⟩ → game.faithful →
    Replay.randomOrder sh → game.resolves e sh →
    let runs := q + (1 + keyed.toNat) * game.M
    sameLaw (Prod.fst <$> game.trials sh) game.original ∧
    sameLaw (Prod.fst <$> Readers.experiment game e sh) game.original ∧
    game.miss e sh = probability (Readers.experiment game e sh) (fun z =>
      game.accepts z.1.1 z.1.2 ∧ ¬ succeeds (game.explainsOriginal z.1.1 z.1.2) z.2.1.2.2.2) ∧
    game.unsupported ≤ game.miss e sh ∧
    game.miss e sh ≤ ((u * (if keyed then 1 else game.M) : Nat) : Cost) /
      Fintype.card game.Nonce + (runs : Cost) * ((width : Cost) / Fintype.card W) +
        probability (game.trials sh) e.issuerEvent + probability (game.trials sh) e.localEvent ∧
    mean (game.trials sh) game.executions ≤ 1 + (runs : Cost)

/-- App. D.C, DATE alone under the keyed profile. Couple a stopped search
    to its unbounded tape. Beyond t reruns the reader emits nothing and
    neither limited reporter scores. This is the induced observation,
    not a complexity statement about the tape implementation. -/
def Recovery.capped : Prop :=
  ∀ {A W : Type} {o : Oracle A W} (r : Replay A W o)
    [Fintype W] [Fintype r.Nonce] (u q width t : Nat)
    (sh : W → Law (List W)) (e : r.Reader),
    r.M = 3 → r.q = q + 3 →
    r.layout ⟨u,1,1,width⟩ → r.faithful → Replay.randomOrder sh → r.resolves e sh →
    let ran := fun z : r.Trial => decide ((List.ofFn fun i => (z.2 i).2).sum ≤ t)
    let stopped := fun z : r.Trial =>
      (z.1, if ran z then some z.2 else none,
        1 + min t (List.ofFn fun i => (z.2 i).2).sum)
    let law := stopped <$> r.trials sh
    let miss := probability (r.trials sh) fun z =>
      r.accepts z.1.1 z.1.2 ∧ ¬ (ran z ∧ r.recovered e z)
    sameLaw (Prod.fst <$> law) r.original ∧
    (∀ z, possible law z → z.2.2 ≤ t+1) ∧ r.unsupported ≤ miss ∧
    miss ≤ (u : Cost)/Fintype.card r.Nonce +
      ((q+6 : Nat) : Cost)*((width : Cost)/Fintype.card W) +
      probability (r.trials sh) (fun z => ran z ∧ e.issuerEvent z) +
      probability (r.trials sh) (fun z => ran z ∧ e.localEvent z) +
      ((q+7 : Nat) : Cost) / ((t+1 : Nat) : Cost)

end CredProofs.Paper
