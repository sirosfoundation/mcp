import CredProofs.Security.Issuer.Prepended

/-! §VII.B. The auxiliary failure is charged on the original experiment. It need not be independent of the switched continuation. -/
namespace CredProofs.Security.Issuer.Comparison
open OracleComp ENNReal Schemes Primitives

open Lemmas.Probability.Expectation Lemmas.Probability.Events Lemmas.Probability.Distance
open Lemmas.Probability.Bind Prepended
variable {K I R Y S D : Type} (rule : Provider K I R Y S D)
  (p : Profile) (k : K) (r : Nat) (adm : R → Prop)

def actual (w : List R × Option Y) := succeeds (rule.win k w.1) w.2

def extended (a : Option (Option R × D)) (w : List R × Option Y) :=
  succeeds (fun y => succeeds (fun v => rule.win k (v.1.toList ++ w.1) y) a) w.2

theorem point (dec : rule.Decomposes) (fit : rule.fits p)
    (sup : p = .bbs → rule.supplied k r adm)
    (w : List R × Option Y) :
    fee (actual rule k w) ≤
      probability (rule.auxiliary k) (fun a => extended rule k a w) + feeAux p r := by
  by_cases ok : actual rule k w
  · rw [fee_true ok]
    obtain ⟨y,hy,win⟩ := ok
    have le := loss rule p k r adm dec fit sup w.1 y win
    let B := fun a => extended rule k a w
    have h : probability (rule.auxiliary k) (fun a => ¬B a) ≤ feeAux p r :=
      (prob_mono _ fun _ _ f g => f ⟨y,hy,g⟩).trans le
    unfold probability at h ⊢
    rw [prEvent_not_eq_one_sub] at h
    exact (tsub_le_iff_right.mp h).trans_eq (add_comm _ _)
  · rw [fee_false ok]
    exact zero_le

theorem averaged (dec : rule.Decomposes) (fit : rule.fits p)
    (sup : p = .bbs → rule.supplied k r adm) (prior : Law (List R × Option Y))
    (provider : Option (Option R × D) → Cost) (ε : Cost)
    (step : ∀ a, possible (rule.auxiliary k) a →
      probability prior (extended rule k a) ≤ provider a + ε) :
    probability prior (actual rule k) ≤ mean (rule.auxiliary k) provider + ε + feeAux p r := by
  let left := fun w => probability (rule.auxiliary k) (fun a => extended rule k a w)
  have change : mean prior left = mean (rule.auxiliary k) (fun a =>
      probability prior (extended rule k a)) := by
    have h := (EvalDistEq.bind_bind_swap prior (rule.auxiliary k)
      (fun w a => pure (w,a))).prEvent_eq (fun z => extended rule k z.2 z.1)
    change probability _ _ = probability _ _ at h
    rw [bind_probability,bind_probability] at h
    simpa only [probability,bind_pure_comp,prEvent_map,left] using h
  rw [← charge]
  refine (monotone _ _ _ (fun w _ => point rule p k r adm dec fit sup w) ).trans ?_
  rw [Lemmas.Probability.Expectation.add,constant,change]
  exact add_le_add ((monotone _ _ _ step).trans_eq
    (by rw [Lemmas.Probability.Expectation.add,constant])) le_rfl

end CredProofs.Security.Issuer.Comparison
