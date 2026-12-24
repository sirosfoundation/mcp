import CredProofs.Security.Concrete.RangeRetry

/-! App. E.C. The visible timeout event meets the upper bound. This equality survives any common prefix that keeps the timeout visible. -/
namespace CredProofs.Security.Concrete.RangeCharge
open OracleComp ENNReal Schemes Primitives

open Lemmas.Probability.Expectation Lemmas.Probability.Distance Lemmas.Probability.Rate
open MeasureTheory
noncomputable section
variable {X Y : Type}

structure Charge (p q : Law X) (event : X → Prop) (cost : Cost) : Prop where
  clear : probability p event = 0
  hit : probability q event = cost
  le : distance p q ≤ cost

theorem exact_tv {p q : Law X} {event : X → Prop} {cost : Cost}
    (h : Charge p q event cost) : distance p q = cost := by
  let : MeasurableSpace X := ⊤
  have b : probability q event ≤ probability p event + distance q p :=
    prEvent_le_prEvent_add_measureETVDist _ _ _ Measurable.of_discrete
  rw [h.hit,h.clear,zero_add,Lemmas.Probability.Distance.symmetry] at b
  exact le_antisymm h.le b

theorem stopped (x : X) (e : X → Prop) (no : ¬e x) :
    Charge (pure x) (pure x) e 0 := by
  have clear : probability (pure x) e = 0 := by simp [probability,no]
  exact ⟨clear,clear,(distance_self _).le⟩

theorem bind (p : Law X) (a b : X → Law Y) (event : Y → Prop) (cost : X → Cost)
    (h : ∀ x, possible p x → Charge (a x) (b x) event (cost x)) :
    Charge (p >>= a) (p >>= b) event (mean p cost) :=
  ⟨toss p a _ _ fun x hx => (h x hx).clear,
   under p b _ _ fun x hx => (h x hx).hit,
   integrate p a b cost fun x hx => (h x hx).le⟩

theorem fixed (p : Law X) (a b : X → Law Y) (event : Y → Prop) (cost : Cost)
    (h : ∀ x, possible p x → Charge (a x) (b x) event cost) :
    Charge (p >>= a) (p >>= b) event cost := by
  have c := bind p a b event (fun _ => cost) h
  rwa [constant] at c

theorem through (p q : Law X) (e : X → Prop) (c : Cost) (f : X → Y) (test : Y → Prop)
    (h : Charge p q e c) (ok : ∀ x, test (f x) ↔ e x) :
    Charge (f <$> p) (f <$> q) test c := by
  have eq (m : Law X) : probability (f <$> m) test = probability m e := by
    rw [probability, prEvent_map]
    exact pointwise _ _ _ fun x _ => ok x
  exact ⟨(eq p).trans h.clear,(eq q).trans h.hit,(distance_map f p q).trans h.le⟩

open Concrete.RangeRetry Schemes.Honest
theorem attempt (r : Law X) (u : Law (Option X)) (b : Finset Word) (i : Nat)
    (law : u =ᵈ (do
      let stop ← expire b i
      if stop then pure none else some <$> r)) :
    Charge (some <$> r) u (· = none) (payment b i) := by
  refine ⟨by simp [probability],?_,?_⟩
  · refine (law.prEvent_eq _).trans ?_
    refine (decide_at _ _ _ (· = true) ?_).trans (rate b i)
    intro z _ y hy
    cases z <;> simp [possible] at hy ⊢
    · obtain ⟨x,_,rfl⟩ := hy
      simp
    · exact hy
  · rw [distance_congr (show some <$> r =ᵈ some <$> r from EvalDistEq.rfl) law]
    exact (erase b r i).le
end

end CredProofs.Security.Concrete.RangeCharge
