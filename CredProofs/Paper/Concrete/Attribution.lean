import CredProofs.Schemes.Installation

/-! §VII.C–D, Appendix C. The four profiles share the implication.
    Each installation owes its own actual comparison experiment and reader. -/
namespace CredProofs.Paper
open Model Schemes Primitives

/-- §VII.C–D, prop:after-shows, eq:interleaved-main, tab:three-cores.
    The same prefix law contains the sampled registration, service state,
    actual prior calls and successful entitled rows. Neither private log
    nor freshness exclusions are inputs to replay. -/
def Prop.afterShows : Prop :=
  ∀ {A W : Type} {o : Oracle A W} (game : Replay A W o)
    [Fintype W] [Fintype game.Nonce] (p : Profile) (b : Counts)
    (r width : Nat) (sh : W → Law (List W)) (e : game.Reader) (x : Installation game)
    [Fintype x.Key],
    0 < r → uniform x.keys → x.policy p b → x.supply p r → x.shows p b r →
    game.M = p.growth → game.q + game.M = b.post + p.extra →
    x.wiring p b width → game.faithful → Replay.randomOrder sh → game.resolves e sh →
    x.survives p b e sh → x.reporter p b sh →
    x.freshUnsupported p b ≤ game.unsupported ∧ game.unsupported ≤ game.miss e sh ∧
    game.miss e sh ≤ p.total b r (Fintype.card game.Nonce)
      ((width : Cost)/Fintype.card W) (x.residual e sh) (x.exposure p b r) ∧
    x.exposure p b r ≤ p.exposure b r ∧ x.bounded p b ∧
    mean (game.trials sh) game.executions ≤ (p.executions b : Cost)

/-- §VII.A and Appendix B.2, DATE-only and disjoint profiles.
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
    game.unsupported ≤ game.miss e sh ∧
    game.miss e sh ≤ ((u * (if keyed then 1 else game.M) : Nat) : Cost) /
      Fintype.card game.Nonce + (runs : Cost) * ((width : Cost) / Fintype.card W) +
        probability (game.trials sh) e.issuerEvent + probability (game.trials sh) e.localEvent ∧
    mean (game.trials sh) game.executions ≤ 1 + (runs : Cost)

end CredProofs.Paper
