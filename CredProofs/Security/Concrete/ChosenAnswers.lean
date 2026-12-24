import CredProofs.Lemmas.Probability.Shuffled

/-! App. E.C. Equality at each fixed challenge extends to cache-selected answers when the answer choice depends only on the reconstructed query. -/
namespace CredProofs.Security.Concrete.ChosenAnswers
open OracleComp ENNReal

variable {X Y W A : Type}

/-- An address can be read back from every candidate transcript. On the event
    of seeing one particular transcript, the answers selected by the cache
    are therefore fixed. -/
theorem event (step : X → W → A) (route : A → W)
    (stable : ∀ t u v, route (step t u) = route (step t v))
    (start : W) (x : X) (a : A) :
    step x (route (step x start)) = a ↔ step x (route a) = a := by
  constructor
  · intro h
    have e : route (step x start) = route a := (stable x start _).trans (congrArg route h)
    rw [← e,h]
  · intro h
    have e : route (step x start) = route a := (stable x start _).trans (congrArg route h)
    rw [e,h]

theorem selected (p : Law X) (q : Law Y) (step : X → W → A) (back : Y → W → A)
    (route : A → W) (start : W)
    (left : ∀ t u v, route (step t u) = route (step t v))
    (right : ∀ t u v, route (back t u) = route (back t v))
    (fixed : ∀ w, (fun t => step t w) <$> p =ᵈ (fun t => back t w) <$> q) :
    (fun t => step t (route (step t start))) <$> p =ᵈ
      (fun t => back t (route (back t start))) <$> q := by
  apply Lemmas.Probability.Shuffled.evalDistEq_of_forall_eq
  intro a
  have eq := (fixed (route a)).prEvent_eq (· = a)
  rw [prEvent_map,prEvent_map] at eq ⊢
  simp only [event step route left start _ a,event back route right start _ a]
  exact eq

end CredProofs.Security.Concrete.ChosenAnswers
