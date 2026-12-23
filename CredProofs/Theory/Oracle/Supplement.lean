import CredProofs.Paper.Generic.AppendixC
import CredProofs.Lemmas.Probability.Events

/-! §V.D. Evaluate the exceptional row on the independent genuine candidate. The conditional comparison uses each successful auxiliary draw. -/
namespace CredProofs.Theory.Oracle.Supplement
open OracleComp ENNReal Model Primitives

open Lemmas.Probability.Expectation Lemmas.Probability.Events

variable {Q S Z : Type}
def prepend (f : Q → S → Law (List Q × Z)) (r : Q × Option S) :
    Law (Option (List Q × Z)) := do
  let some a := r.2 | return none
  let (l,z) ← f r.1 a
  return some (r.1::l,z)

theorem one (p : Law (List Q × Z)) (f : Q → S → Law (List Q × Z)) (candidate : Z → Q)
    (test : List Q → Z → Prop) (ε : Cost)
    (keep : ∀ m l z, test l z → candidate z ≠ m → test (m::l) z)
    (r : Q × Option S) (ok : ∀ a, r.2 = some a → distance p (f r.1 a) ≤ ε) :
    probability p (fun y => test y.1 y.2) ≤
      probability (prepend f r) (succeeds (fun y => test y.1 y.2)) + ε + fee (r.2 = none) +
      probability p (fun y => candidate y.2 = r.1) := by
  rcases r with ⟨m,_|a⟩
  · rw [fee_true rfl]
    exact (prEvent_le_one _).trans ((le_add_left le_rfl).trans (le_add_right le_rfl))
  · let event := fun y : List Q × Z => test (m::y.1) y.2
    let drop := fun y : List Q × Z => candidate y.2 = m
    let : MeasurableSpace (List Q × Z) := ⊤
    have H := (prEvent_le_prEvent_add_measureETVDist p (f m a) event Measurable.of_discrete).trans
      (add_le_add le_rfl (ok a rfl))
    have law : probability (prepend f (m,some a)) (succeeds (fun y => test y.1 y.2)) =
        probability (f m a) event := by
      have eq : prepend f (m,some a) = (fun y => some (m::y.1,y.2)) <$> f m a := by
        simp only [prepend,map_eq_bind_pure_comp,Function.comp_def]
      unfold probability
      rw [eq,prEvent_map]
      apply prEvent_congr
      intro y
      simp only [succeeds,Option.some.injEq,event]
      constructor
      · rintro ⟨z,rfl,h⟩
        exact h
      · exact fun h => ⟨_,rfl,h⟩
    rw [law,fee_false (show ¬ (some a : Option S) = none from nofun),add_zero]
    refine le_trans (b := probability p (fun y => event y ∨ drop y))
      (prEvent_mono _ _ _ (fun y h => or_iff_not_imp_right.mpr (keep m y.1 y.2 h))) ?_
    exact (prEvent_or_le _ _ _).trans (add_le_add H le_rfl)

theorem independent_supplement : Paper.Lem.supplement := by
  intro Q S Z draw real provider candidate test δ η ε keep deny collision bound
  let cost := fun r : Q × Option S => probability real (fun y => candidate y.2 = r.1)
  have hc : mean draw cost ≤ η := by
    rw [bind_probability] at collision
    apply le_trans _ collision
    refine monotone _ _ _ fun r _ => ?_
    have H : (do return (r,← real)) = Prod.mk r <$> real := by
      simp only [map_eq_bind_pure_comp,Function.comp_def]
    rw [H]
    unfold cost probability
    rw [prEvent_map]
  let see := succeeds (fun y : List Q × Z => test y.1 y.2)
  have H := monotone draw (fun _ => probability real (fun z => test z.1 z.2))
    (fun r => probability (prepend provider r) see + ε + fee (r.2 = none) + cost r)
    (fun r hr => one real provider candidate test ε keep r
      (fun a ha => bound r.1 a (by rw [← ha]; exact hr)))
  simp only [Lemmas.Probability.Expectation.add,constant,charge,← bind_probability] at H
  exact H.trans (add_le_add (add_le_add le_rfl deny) hc)

end CredProofs.Theory.Oracle.Supplement
