import CredProofs.Schemes.Comparison
import CredProofs.Schemes.Direct
import CredProofs.Schemes.FullReport
import CredProofs.Lemmas.Probability.OptionalProjection
import CredProofs.Lemmas.Probability.Events

/-! §VII.A. Price the earlier observation and missing projection once, then apply the same continuation. -/
namespace CredProofs.Security.Privacy.Source
open OracleComp ENNReal Schemes Primitives

open Model Lemmas.Probability.Distance Lemmas.Probability.OptionalProjection
open Lemmas.Probability.Expectation Lemmas.Probability.Events

theorem projection {B Z : Type} (s : Source B Z) (q : Law Z) (hs : s.supports q) :
    distance s.retained q ≤ s.error + s.missing :=
  unmask s.cut s.actual s.simulated s.retained q s.error s.missing
    hs.1 hs.2.2.1 hs.2.2.2 hs.2.1

theorem clip {T X : Type} (p : Law T) (hit : T → Prop) (x y : T → Law X)
    (ok : contactOnly p hit x y) :
    distance (p >>= x) (p >>= y) ≤ probability p hit := by
  rw [← charge]
  apply integrate
  intro t ht
  by_cases h : hit t
  · rw [fee_true h]
    let : MeasurableSpace X := ⊤
    exact measureETVDist_le_one _ _
  · rw [distance_congr (ok t ht h) EvalDistEq.rfl,distance_self]
    exact zero_le

theorem common :
  ∀ {K T X Y : Type} (keys : Law K) (draw : K → Law T) (hit : K → T → Prop)
    (real sim : K → T → Law X) (observe : K → X → Law Y) (m r : Nat),
    0 < r →
    (∀ k, possible keys k → contactOnly (draw k) (hit k) (real k) (sim k)) →
    (∀ k, possible keys k → probability (draw k) (hit k) ≤ (m : Cost) / r) →
    distance (keys >>= fun k => (draw k >>= real k) >>= observe k)
      (keys >>= fun k => (draw k >>= sim k) >>= observe k) ≤ (m : Cost) / r := by
  intro K T X Y keys draw hit real sim observe m r _ ok bound
  apply distance_bind_le_on_support
  intro k hk
  exact (distance_bind_le_of_common_kernel _ _ _).trans
    ((clip _ _ _ _ (ok k hk)).trans (bound k hk))

theorem dominated {A W P : Type} (t : Table A W) (keys : P → List A)
    (p : Law (Option P × Table A W)) : part id (mark t keys <$> p) p := by
  intro test
  rw [prEvent_map]
  apply prEvent_mono
  rintro ⟨q,v⟩ ⟨y,h,hy⟩
  cases q with
  | none => exact (Option.some.inj (show some (none,v) = some y from h)).symm ▸ hy
  | some p =>
    by_cases hit : (keys p).any (fun a => (t a).isSome)
    · simp [mark,hit] at h
    · simp only [id_eq,mark,hit,Bool.false_eq_true,ite_false,Option.some.injEq] at h
      rw [h]
      exact hy

theorem unmark :
  ∀ {A W B Z P : Type} (s : Source B Z) (q : Law Z) (t : Table A W)
    (keys : P → List A) (left right : Law (Option P × Table A W))
    (k : Z → Law (Option (Option P × Table A W))) (m r : Nat),
    0 < r → s.supports q → s.error + s.missing ≤ ((2 : Cost)^250)⁻¹ →
    sameLaw (mark t keys <$> left) (s.retained >>= k) →
    sameLaw (mark t keys <$> right) (q >>= k) →
    probability left (fun z => mark t keys z = none) ≤ (m : Cost)/r →
    distance left right ≤ heldFee r m := by
  intro A W B Z P s q t keys left right k m r _ hs lim l u old
  have move := (distance_bind_le_of_common_kernel _ _ k).trans ((projection s q hs).trans lim)
  have visible := (distance_congr l u).trans_le move
  have missing : probability (mark t keys <$> left) (· = none) ≤ (m : Cost)/r := by
    simpa only [probability,prEvent_map] using old
  rw [heldFee,add_comm]
  exact unmask id _ _ _ _ _ _ visible (dominated _ _ _) (dominated _ _ _) missing

theorem reports :
  ∀ {A B W P Q F N X : Type} (t : Table B W) (name : N)
    (pack : N → P → Q → Table A W → Table B W → X) (judge : X → Bool)
    (a b : Law (F × Option P × Table A W))
    (x y : F → Law (Option Q × Table B W)),
    sameLaw a b →
    (∀ z, possible a z → z.2.1.isSome → sameLaw (x z.1) (y z.1)) →
    sameLaw (FullReport.report name pack judge <$> FullReport.display t a x)
      (FullReport.report name pack judge <$> FullReport.display t b y) := by
  intro A B W P Q F N X t name pack judge a b x y same ok
  apply EvalDistEq.map
  unfold FullReport.display
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_left same _)
  apply EvalDistEq.bind_congr_of_support
  rintro ⟨f,p,u⟩ h
  cases p with
  | none => exact EvalDistEq.rfl
  | some z =>
    simp only [Option.isSome_some,ite_true]
    exact EvalDistEq.bind_left (ok _ h rfl) _

end CredProofs.Security.Privacy.Source
