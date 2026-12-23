import CredProofs.Lemmas.Probability.Expectation
import CredProofs.Lemmas.Probability.Bind

/-! §V. Coupling through a bad event and finite list bounds for reachable choices. -/
namespace CredProofs.Lemmas.Probability.Events
open OracleComp OracleSpec ENNReal MeasureTheory

open Expectation Distance

variable {A X Y : Type}
open scoped Classical in
noncomputable def fee (p : Prop) : Cost := if p then 1 else 0

theorem fee_true {P : Prop} (h : P) : fee P = 1 := by simp [fee,h]
theorem fee_false {P : Prop} (h : ¬P) : fee P = 0 := by simp [fee,h]

theorem charge (p : Law X) (bad : X → Prop) :
    mean p (fun x => fee (bad x)) = probability p bad := by
  classical
  unfold mean probability
  rw [prEvent_eq_tsum_ite p bad]
  refine tsum_congr fun x => ?_
  by_cases h : bad x <;> simp [fee,h]

theorem through_event (p : Law X) (f g : X → Y) (bad : X → Prop)
    (same : ∀ x, possible p x → ¬ bad x → f x = g x) :
    distance (f <$> p) (g <$> p) ≤ probability p bad := by
  rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp,← charge]
  apply integrate
  intro x hx
  by_cases h : bad x
  · rw [fee_true h]
    let : MeasurableSpace Y := ⊤
    exact measureETVDist_le_one _ _
  · simp only [Function.comp_def,same x hx h,distance_self,zero_le]

theorem over_list (p : Law X) (xs : List A) (hit : A → X → Prop) (β : Cost)
    (h : ∀ a ∈ xs, probability p (hit a) ≤ β) :
    probability p (fun x => ∃ a ∈ xs, hit a x) ≤ xs.length * β := by
  induction xs with
  | nil => simp [probability]
  | cons a xs ih =>
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    exact (prEvent_or_le _ _ _).trans (add_le_add (h a (by simp))
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem same_decision (p : Law X) (l r bad : X → Prop)
    (eq : ∀ x, possible p x → (l x ↔ r x)) :
    probability p (fun x => l x ∧ bad x) = probability p (fun x => r x ∧ bad x) :=
  le_antisymm (Bind.prob_mono p (fun x hx h => ⟨(eq x hx).mp h.1,h.2⟩))
    (Bind.prob_mono p (fun x hx h => ⟨(eq x hx).mpr h.1,h.2⟩))

end CredProofs.Lemmas.Probability.Events
