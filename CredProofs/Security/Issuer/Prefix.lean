import CredProofs.Schemes.Installation
import CredProofs.Lemmas.Probability.Events

/-! §VII.B–C. Freshness tests act on the prior trail. Replay and original execution retain the same random phase. -/
namespace CredProofs.Security.Issuer.Prefix
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)

variable (sh : W → Law (List W))

def given (h : Phase A W game.Issuer game.State game.Row) : Law game.Trial :=
  ({game with first := pure h} : Replay A W o).trials sh

theorem distribute {H Z Y : Type} (P : Law H) (Q : Law Z) (f : H → Z) (T : Z → Law Y)
    (same : sameLaw (f <$> P) Q) : (P >>= fun a => T (f a)) =ᵈ (Q >>= T) := by
  have law : (f <$> P >>= T) =ᵈ (Q >>= T) := EvalDistEq.bind_left same T
  rwa [bind_map_left] at law

theorem fix_search (h : Phase A W game.Issuer game.State game.Row)
    (x : game.Context) (w : game.Words) (i : Fin game.M) (j : Fin (game.q+game.M)) (vs : List W) :
    ({game with first := pure h} : Replay A W o).search x w i j vs = game.search x w i j vs := by
  induction vs with
  | nil => rfl
  | cons a xs ih =>
    simp only [search,ih]
    rfl

theorem fix_find (h : Phase A W game.Issuer game.State game.Row)
    (x : game.Context) (w : game.Words) :
    ({game with first := pure h} : Replay A W o).find sh x w = game.find sh x w := by
  funext i
  have same (y : game.Run) :
      ({game with first := pure h} : Replay A W o).location y i = game.location y i := rfl
  have act : ({game with first := pure h} : Replay A W o).run x w = game.run x w := rfl
  simp only [find,fix_search,same,act]
  cases game.location (game.run x w) i <;> rfl

theorem conditional (policy : x.policy p b) :
    (do let s ← x.prior p b
        given (game:=game) sh s.1) =ᵈ game.trials sh := by
  refine EvalDistEq.trans (distribute (x.prior p b) game.first Prod.fst (fun h => given (game:=game) sh h) policy.2.1) ?_
  simp only [given,trials,contexts,bind_assoc,pure_bind,fix_find]
  rfl

theorem fresh (policy : x.policy p b) : x.freshUnsupported p b ≤ game.unsupported := by
  let cond : Phase A W game.Issuer game.State game.Row → Law (game.Context × game.Run) := fun h => ({game with first := pure h} : Replay A W o).original
  let source : Law ((game.Context × game.Run) × List game.Nonce × List x.Bare) := do
    let (h,l) ← x.prior p b
    let z ← cond h
    return (z,l)
  have law : Prod.fst <$> source =ᵈ game.original := by
    refine EvalDistEq.trans ?_ ((distribute (x.prior p b) game.first Prod.fst (fun h => cond h) policy.2.1).trans ?_)
    · simp only [source,map_bind,map_pure,bind_pure]
      rfl
    · simp only [cond,original,contexts,bind_assoc,pure_bind]
      rfl
  unfold Replay.unsupported probability
  rw [← law.prEvent_eq,prEvent_map]
  exact prob_mono source (fun _ _ h => h.2)

theorem conditional_mean (policy : x.policy p b) (E : game.Trial → Prop) :
    probability (game.trials sh) E =
      mean x.keys (fun k => mean (x.eager p b k) (fun z =>
        probability (given (game:=game) sh (x.phase k z.1 z.2.table z.2.entitled)) E)) := by
  refine (conditional x p b sh policy |>.prEvent_eq E).symm.trans ?_
  simp only [Installation.prior,bind_assoc,pure_bind]
  change probability _ _ = _
  rw [bind_probability]
  exact congrArg (mean x.keys) (funext fun _ => bind_probability _ _ _)

end

end CredProofs.Security.Issuer.Prefix
