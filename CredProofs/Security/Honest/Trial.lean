import CredProofs.Security.Honest.Predicates

/-! App. C. Account for an attempted issuance followed by the nonce and the two status tests. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Honest.Trial
open OracleComp ENNReal Schemes Primitives

open Schemes.Honest Lemmas.Probability.Rate Lemmas.Probability.Events CredProofs.Security.Honest.Predicates
variable {S N : Type}

theorem accepted (m : Fin 6 → Nat) (a : S) (n : N) (y : Status) :
    success m (S := S) (N := N) ([(m,a)],some (n,y)) ↔ pass y := by
  constructor
  · rintro ⟨_,_,_,_,eq,h⟩
    cases eq
    exact h
  · exact fun h => ⟨a,n,y,rfl,rfl,h⟩

theorem single (m : Fin 6 → Nat) (sign : Law (Option S))
    (nonce : Law N) (wallet : S → N → Law Status) (price : Cost)
    (p : ∀ a, possible sign (some a) → ∀ n, probability (wallet a n) pass = price) :
    probability (attempt m sign nonce wallet) (success m) =
      probability sign (· ≠ none) * price := by
  apply contingent
  rintro (_|a) h
  · simp [probability,fee,success]
  · rw [fee_true (by simp),one_mul]
    apply toss
    intro n _
    refine Eq.trans ?_ (p a h n)
    apply decide_at
    intro y _ z hz
    rw [eq_of_mem_support_pure _ hz]
    exact accepted _ _ _ _

theorem transform (draw : Law Status) (f : Status → Status) (event : Prop)
    (h : ∀ z, pass (f z) ↔ event ∧ pass z) :
    probability (do return f (← draw)) pass = fee event * probability draw pass := by
  by_cases ok : event
  · rw [fee_true ok,one_mul]
    apply decide_at
    intro y _ z hz
    rw [eq_of_mem_support_pure _ hz,h]
    exact and_iff_right ok
  · rw [fee_false ok,zero_mul]
    apply prEvent_eq_zero_of_forall_mem_support
    intro z hz
    simp only [mem_support_bind_iff,mem_support_pure_iff] at hz
    obtain ⟨y,_,rfl⟩ := hz
    exact fun e => ok ((h y).mp e).1

theorem not_refused (sign : Law (Option S)) :
    probability sign (· ≠ none) = 1 - probability sign (· = none) :=
  prEvent_not_eq_one_sub _ _

theorem price {A : Type} (p : Law A) (f : A → Law Status)
    (P : A → Prop) (C : Prop) (k : Cost)
    (h : ∀ a, possible p a →
      probability (f a) Predicates.pass = fee (P a ∧ C) * k) :
    probability (p >>= f) Predicates.pass = fee C * (probability p P * k) := by
  rw [← mul_assoc,mul_comm (fee C),mul_assoc]
  apply contingent
  intro a ha
  rw [h a ha,← mul_assoc]
  by_cases aok : P a
  · rw [and_iff_right aok,fee_true aok,one_mul]
  · rw [fee_false (show ¬(P a ∧ C) from fun e => aok e.1),fee_false aok,zero_mul,zero_mul,zero_mul]

end CredProofs.Security.Honest.Trial
