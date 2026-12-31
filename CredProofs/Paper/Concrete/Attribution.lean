import CredProofs.Model.Partners
import CredProofs.Schemes.Readers
/-! Single-wallet recovery, App. D (annexes/recovery.tex). -/
namespace CredProofs.Paper
open Model Schemes Primitives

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
