import CredProofs.Security.Issuer.Report
import CredProofs.Applied.Recovery

/-! §VII.B–C. Apply the replay bound and the reporter comparison to the same unfiltered prefix. -/
namespace CredProofs.Applied.Attribution
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)

open Security.Issuer Security.Issuer.Stage
variable (sh : W → Law (List W)) (e : game.Reader)

theorem cases_five (w : Ticket x) :
    x.wins w ↔ x.event 0 w ∨ x.event 1 w ∨ x.event 2 w ∨ x.event 3 w ∨ x.event 4 w := by
  cases h : w.output with
  | none => simp [Installation.wins,Installation.event,succeeds,h]
  | some out =>
    simp [Installation.wins,Installation.event,succeeds,Provider.win,Alternatives.bundled,
      h,Fin.exists_fin_succ]

theorem keyed (survives : x.survives p b e sh) (hk : p.1 = true) :
    x.residual e sh ≤ x.split := by
  have none : probability (game.trials sh) e.localEvent = 0 :=
    prEvent_eq_zero_of_forall_mem_support _ _ (survives.1 hk)
  rw [Installation.residual,none,add_zero]
  have sub : probability x.provider x.wins ≤ probability x.provider (fun w =>
      (x.event 0 w ∨ x.event 1 w ∨ x.event 2 w) ∨ (x.event 3 w ∨ x.event 4 w)) :=
    prob_mono _ fun w _ h => by
      rw [cases_five] at h
      tauto
  exact sub.trans ((prEvent_or_le _ _ _).trans (add_le_add
    ((prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_or_le _ _ _))) (prEvent_or_le _ _ _)))

theorem consequence [Fintype W] [Fintype game.Nonce] (width : Nat)
    (dec : x.registration.Decomposes) (policy : x.policy p b) (sup : x.supply p r)
    (counts : game.q + game.M = b.post + p.extra)
    (wire : x.wiring p b width) (faith : game.faithful) (order : Replay.randomOrder sh)
    (join : game.resolves e sh) (survives : x.survives p b e sh) (report : x.reporter p b sh)
    (all : ∀ k, possible x.keys k → stage x p b r k) :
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
        ((width : Cost)/Fintype.card W) (x.residual e sh) (x.exposure .ps b r)) := by
  have layout := wire (priority x p b r policy all)
  obtain ⟨_,unsupported,miss,effort⟩ :=
    Theory.Oracle.Partners.replay game _ sh e layout faith order join
  simp only [one_mul,counts] at miss effort
  have issuer := Report.total x p b r sh e dec policy sup survives report all
  have main : game.miss e sh ≤ p.total b r (Fintype.card game.Nonce)
      ((width : Cost)/Fintype.card W) (x.residual e sh) (x.exposure p b r) := by
    refine miss.trans ((add_le_add (add_le_add le_rfl issuer) le_rfl).trans_eq ?_)
    rw [Profile.total,Installation.residual,Nat.mul_comm p.anticipated]
    ac_rfl
  refine ⟨Prefix.fresh x p b policy,unsupported,main,exposure x p b r all,
    Budget.limits x p b r sh report all,?_,?_,?_⟩
  · rw [Profile.executions,Nat.cast_add,Nat.cast_one,add_comm]
    exact effort
  · intro h
    have le := keyed x p b sh e survives h
    exact ⟨cases_five x,le,
      main.trans (add_le_add (add_le_add (add_le_add le_rfl le) le_rfl) le_rfl)⟩
  · intro eq card
    subst p
    rwa [card] at main

end

end CredProofs.Applied.Attribution
