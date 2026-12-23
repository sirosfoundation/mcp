import CredProofs.Lemmas.Probability.Independent
import CredProofs.Lemmas.Probability.Events

/-! App. C. Exact probabilities through a continuation and independent checks, with explicit support. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Lemmas.Probability.Rate
open OracleComp ENNReal MeasureTheory

open Independent Expectation Events
variable {A B : Type} {n : Nat}

theorem pointwise (p : Law A) (E H : A → Prop)
    (h : ∀ a, possible p a → (E a ↔ H a)) :
    probability p E = probability p H :=
  le_antisymm (Bind.prob_mono _ fun a ha => (h a ha).mp)
    (Bind.prob_mono _ fun a ha => (h a ha).mpr)

theorem pure_event (p : Law A) (E : A → Prop) (b : Prop)
    (h : ∀ a, possible p a → (E a ↔ b)) : probability p E = fee b := by
  rw [pointwise p E (fun _ => b) h]
  by_cases hb : b <;> simp [probability,hb,fee]

theorem under (p : Law A) (k : A → Law B) (E : B → Prop) (cost : A → Cost)
    (h : ∀ a, possible p a → probability (k a) E = cost a) :
    probability (p >>= k) E = mean p cost := by
  rw [bind_probability]
  exact le_antisymm (monotone _ _ _ fun a ha => (h a ha).le)
    (monotone _ _ _ fun a ha => (h a ha).ge)

theorem toss (p : Law A) (k : A → Law B) (E : B → Prop) (cost : Cost)
    (h : ∀ a, possible p a → probability (k a) E = cost) :
    probability (p >>= k) E = cost :=
  (under _ _ _ (fun _ => cost) h).trans (constant _ _)

theorem contingent (p : Law A) (k : A → Law B) (E : B → Prop) (admitInput : A → Prop)
    (price : Cost)
    (h : ∀ a, possible p a → probability (k a) E = fee (admitInput a) * price) :
    probability (p >>= k) E = probability p admitInput * price := by
  rw [under _ _ _ _ h,← charge]
  unfold mean
  simp only [← mul_assoc,ENNReal.tsum_mul_right]

theorem decide_at (p : Law A) (k : A → Law B) (E : B → Prop) (H : A → Prop)
    (h : ∀ a, possible p a → ∀ b, possible (k a) b → (E b ↔ H a)) :
    probability (p >>= k) E = probability p H :=
  (under _ _ _ _ fun a ha => pure_event _ E _ (h a ha)).trans (charge p H)

theorem live (p : Law A) (E : A → Prop) (ok : probability p E ≠ 0) :
    ∃ a, possible p a ∧ E a := by
  by_contra! no
  exact ok (prEvent_eq_zero_of_forall_mem_support p E no)

theorem live_of_failure (p : Law A) (E : A → Prop)
    (h : probability p (fun a => ¬ E a) < 1) :
    ∃ a, possible p a ∧ E a := by
  by_contra! no
  exact h.ne (prEvent_eq_one_of_forall_mem_support _ _ no)

theorem each (p : Law A) (f : Fin n → A → Prop) (c : Cost)
    (h : ∀ i, probability p (f i) = c) :
    probability (independent n (X := fun _ => A) (fun _ => p)) (fun v => ∀ i, f i (v i)) = c^n := by
  induction n with
  | zero =>
    simp [independent,probability]
  | succ n ih =>
    rw [draw_succ,pow_succ']
    refine (contingent _ _ _ (f 0) (c^n) ?_).trans ?_
    · intro a _
      simp only [probability,prEvent_map,Fin.forall_fin_succ,Fin.cases_zero,Fin.cases_succ]
      by_cases good : f 0 a
      · rw [fee_true good,one_mul]
        simp only [good,true_and]
        exact ih (fun i => f i.succ) (fun i => h i.succ)
      · simp [good,fee]
    · rw [h 0]

end CredProofs.Lemmas.Probability.Rate
