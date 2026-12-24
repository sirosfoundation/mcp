import CredProofs.Applied.Attribution
import CredProofs.Applied.Singles
import CredProofs.Applied.ServiceVisits
import CredProofs.Security.Holders.Postpone

/-! §VII.B–C. The four interleaved experiments retain the real issuer, public state and table. Each uses its own profile cap. -/
namespace CredProofs.Applied.AfterShows
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)
open Theory.Oracle Security Security.Issuer
open Security.Holders Holders.Batch Schemes.Multiple Schemes.Roster
open Issuer.Multiple Issuer.Roster Issuer.Ledger
variable (a : x.Aux)
variable (pol : x.policy .multiple b) (hk : possible x.keys k) (showing : x.shows .multiple b r)
    (old : Option game.Row) (ha : possible (x.registration.auxiliary k) (some (old,a)))

theorem visible (m : Option x.Aux) :
    Stage.view x .multiple b k m = Postpone.seen x.base x.port <$> joint x b k m := by
  rw [Stage.view,Issuer.Multiple.run,Functor.map_map]
  rfl

include pol hk showing ha in
theorem allDisplays : Stage.close x .multiple b r k a := by
  have split : ∀ q, (access x k).allowed q = true → ∃ d : Law x.base.Credential,
      sameLaw ((access x k).sign q) (do
        if ← (sim x k a).ready q then return some (← d)
        else return none) ∧ distance (some <$> d) ((access x k).sign q) ≤ Profile.multiple.lazyRate r :=
    ((showing k hk).2.2 old a ha).1
  choose d hd using split
  rw [Stage.close,visible,visible]
  refine (triangle _ (Postpone.seen x.base x.port <$> ServiceVisits.intermediate x b k a) _).trans
    (add_le_add ?_ ?_)
  · exact (distance_map _ _ _).trans (ServiceVisits.total x b r k a pol hk showing old ha)
  · exact Postpone.initial x.base x.port (access x k) b (x.judge k) (sim x k a) d
      (Profile.multiple.lazyRate r) hd x.depth (x.controller (x.publish k))

include pol hk showing in
theorem many : Stage.stage x .multiple b r k :=
  ⟨Active.eager x b r k pol hk showing,fun old a ha =>
    ⟨Issuer.Multiple.limits x b k a,allDisplays x b r k a pol hk showing old ha⟩⟩

theorem afterShows : Paper.Prop.afterShows := by
  intro A W o game _ _ p b r width sh e x dec _ _ policy sup showAt _ counts wire faith order join keeps report
  refine Attribution.consequence x p b r sh e width dec policy sup counts wire faith order join keeps report ?_
  intro k hk
  by_cases multi : p = Profile.multiple
  · subst p
    exact many x b r k policy hk showAt
  · exact Singles.one x p b r k multi policy showAt hk

end

end CredProofs.Applied.AfterShows
