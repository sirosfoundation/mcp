import CredProofs.Security.Concrete.Registration
import CredProofs.Security.Issuer.Refusal
import CredProofs.Lemmas.Probability.Split

/-! App. D.E. Conditional signature laws behind the three public reservation coins. Only the analysis draws a conditional signature. -/
namespace CredProofs.Security.Concrete.Readiness
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Lemmas.Probability
noncomputable section

def prices {R : Type} (run : Law (Option R)) (ready : Law Bool) (δ : Cost) : Prop :=
  ∃ d : Law R, sameLaw run (Split.mixture ready d) ∧ distance (some <$> d) run ≤ δ

theorem finite {R : Type} [Inhabited R] (f : Fr → Option R) (run : Law (Option R))
    (ready : Law Bool) (δ : Cost) (source : run = f <$> draw Fr)
    (miss : probability run (· = none) = δ)
    (publicCoin : probability ready (· = false) = δ) :
    prices run ready δ := by
  let : SampleableType Fr := SampleableType.ofFintype _
  have split : sameLaw run (Split.mixture ready (Split.pending f)) := by
    rw [source] at miss ⊢
    exact Split.split f ready (miss.trans publicCoin.symm)
  refine ⟨_,split,?_⟩
  rw [Distance.distance_congr EvalDistEq.rfl split]
  exact (Split.loss ready _).trans publicCoin.le

variable {G H D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H]

theorem psReady (g : G) (h : H) (pair : G → H → D) (key : PSKeys) (m : Vector6) :
    let reg := ps g h pair
    prices (reg.sign key m) reg.ready 0 := by
  let d := PS.issue (draw Frˣ) g (key.1.val,fun i => (key.2 i).val) m
  refine ⟨d,?_,(Distance.distance_self (some <$> d)).le⟩
  change sameLaw (some <$> d) (Split.mixture (pure true) d)
  simp [Split.mixture,sameLaw,map_eq_bind_pure_comp]

variable [DecidableEq G]
theorem bbsReady (h : H) (pair : G → H → D) (P Q : G) (Y : Fin 6 → G)
    (domain : H → Fr) (k : Frˣ) (m : Vector6)
    (nz : Relations.messageBase P Q Y (domain (k.val • h)) m ≠ 0) :
    let reg := bbs h pair P Q Y domain
    prices (reg.sign k m) reg.ready (2 / scalarOrder) := by
  let B := Relations.messageBase P Q Y (domain (k.val • h))
  let : Inhabited (G × Fr) := ⟨(0,0)⟩
  apply finite (fun e => BBS.response B k.val e m) _ _ _ rfl
  · have eq := Issuer.Refusal.bbs (draw Fr) B _ m (atoms Fr) k.ne_zero nz
    rw [order] at eq
    exact eq
  · change probability ((fun e : Fr => decide (e ≠ 0 ∧ e ≠ -1)) <$> draw Fr) (· = false) = _
    have eq := Issuer.Refusal.excluded (draw Fr) 1 (atoms Fr) one_ne_zero
    rw [order] at eq
    rw [probability,prEvent_map,← eq]
    apply congrArg (probability (draw Fr))
    funext a
    by_cases zero : a = 0 <;> simp [zero,add_comm,eq_neg_iff_add_eq_zero]

theorem keyedReady (U H B : G) (Y : Fin 6 → G) (g b : G) (k : Frˣ)
    (q : G × Vector6) (nz : q.1 ≠ 0) (num : Keyed.numerator B Y q.1 q.2 ≠ 0) :
    let reg := sharp U H B Y g b
    prices (reg.sign k q) reg.ready (scalarOrder : Cost)⁻¹ := by
  let v := Keyed.numerator B Y q.1 q.2
  let f := fun e : Fr => if v == 0 || k.val + e == 0 then none else some ((k.val+e)⁻¹ • v,e)
  let : Inhabited (G × Fr) := ⟨(0,0)⟩
  refine finite f _ _ _ ?_ ?_ ?_
  · change Keyed.issue (draw Fr) B Y k.val q.1 q.2 = _
    rw [map_eq_bind_pure_comp,Keyed.issue]
    apply congrArg (fun y : Fr → Law (Option (G × Fr)) => draw Fr >>= y)
    funext a
    simp only [Function.comp_apply,f,v]
    split <;> rfl
  · have eq := Issuer.Refusal.keyed (draw Fr) B Y k.val _ _ (atoms Fr) k.ne_zero nz num
    rw [order] at eq
    exact eq
  · change probability (Keyed.readyCoin (draw Fr)) (· = false) = _
    have eq := atoms Fr 0
    rw [order] at eq
    simpa [probability,Keyed.readyCoin] using eq

end

end CredProofs.Security.Concrete.Readiness
