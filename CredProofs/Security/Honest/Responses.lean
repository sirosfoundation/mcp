import CredProofs.Security.Honest.Wide

/-! App. C. An independent mask in each response coordinate prices the nonzero guards. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Honest.Responses
open OracleComp ENNReal Schemes Primitives

open Schemes.Honest Lemmas.Probability.Rate Lemmas.Probability.Events
variable {F : Type} [Field F] [Fintype F] {n : Nat} (p : Law F)
local notation "s" => (1 - (Fintype.card F : Cost)⁻¹)

noncomputable def masks (n : Nat) : Law (BBS.Response F n) := do
  return (← p, ← p, ← p, ← vector p 5, ← vector p n)

theorem shift (u : uniform p) (x : F) :
    probability p (fun y => y + x ≠ 0) = s := by
  refine (pointwise p _ _ ?_).trans (Guards.rate p u (-x))
  exact fun y _ => not_congr eq_neg_iff_add_eq_zero.symm

theorem batch (u : uniform p) (x : Fin n → F) :
    probability (vector p n) (fun y => ∀ i, y i + x i ≠ 0) = s^n :=
  each p (fun i a => a + x i ≠ 0) _ fun i => shift p u (x i)

theorem accepted (u : uniform p) (x : BBS.Response F n) :
    probability (masks p n) (fun y => nonzero (y + x)) = s^(8+n) := by
  let A := fun a => a + x.1 ≠ 0
  let B := fun b => b + x.2.1 ≠ 0
  let C := fun c => c + x.2.2.1 ≠ 0
  let D := fun d : Fin 5 → F => ∀ i, d i + x.2.2.2.1 i ≠ 0
  let R := fun r : Fin n → F => ∀ i, r i + x.2.2.2.2 i ≠ 0
  have formula : s^(8+n) =
      probability p A * (probability p B * (probability p C *
        (probability (vector p 5) D * probability (vector p n) R))) := by
    unfold A B C D R
    rw [shift p u,shift p u,shift p u,batch p u,batch p u,pow_add]
    ring
  rw [formula]
  unfold masks
  apply contingent
  intro a _
  by_cases ha : A a
  · rw [fee_true ha,one_mul]
    apply contingent
    intro b _
    by_cases hb : B b
    · rw [fee_true hb,one_mul]
      apply contingent
      intro c _
      by_cases hc : C c
      · rw [fee_true hc,one_mul]
        apply contingent
        intro d _
        by_cases hd : D d
        · rw [fee_true hd,one_mul]
          apply decide_at
          intro r _ y hy
          rw [eq_of_mem_support_pure _ hy]
          exact ⟨fun h => h.2.2.2.2,fun hr => ⟨ha,hb,hc,hd,hr⟩⟩
        · rw [fee_false hd,zero_mul]
          apply prEvent_eq_zero_of_forall_mem_support
          intro y hy
          simp only [mem_support_bind_iff,mem_support_pure_iff] at hy
          obtain ⟨_,_,rfl⟩ := hy
          exact fun h => hd h.2.2.2.1
      · rw [fee_false hc,zero_mul]
        apply prEvent_eq_zero_of_forall_mem_support
        intro y hy
        simp only [mem_support_bind_iff,mem_support_pure_iff] at hy
        obtain ⟨_,_,_,_,rfl⟩ := hy
        exact fun h => hc h.2.2.1
    · rw [fee_false hb,zero_mul]
      apply prEvent_eq_zero_of_forall_mem_support
      intro y hy
      simp only [mem_support_bind_iff,mem_support_pure_iff] at hy
      obtain ⟨_,_,_,_,_,_,rfl⟩ := hy
      exact fun h => hb h.2.1
  · rw [fee_false ha,zero_mul]
    apply prEvent_eq_zero_of_forall_mem_support
    intro y hy
    simp only [mem_support_bind_iff,mem_support_pure_iff] at hy
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := hy
    exact fun h => ha h.1


theorem before (f : BBS.Response F n → Word → Law Status)
    (u : uniform p) (x : Word → BBS.Response F n) (C : Prop) (k : Cost)
    (h : ∀ a w, probability (f a w) Predicates.pass =
      fee (C ∧ decode (F:=F) w ≠ 0 ∧ nonzero (a+x w)) * k) :
    probability (do let a ← masks p n; let w ← word; f a w) Predicates.pass =
      fee C * (probability word (fun w => decode (F:=F) w ≠ 0) * (s^(8+n)*k)) := by
  refine ((EvalDistEq.bind_bind_swap (masks p n) word f).prEvent_eq Predicates.pass).trans ?_
  by_cases good : C
  · rw [fee_true good,one_mul]
    apply contingent
    intro w _
    by_cases valid : decode (F:=F) w ≠ 0
    · rw [fee_true valid, one_mul,← accepted p u (x w)]
      apply contingent
      intro a _
      rw [h, and_iff_right good, and_iff_right valid]
    · rw [fee_false valid,zero_mul]
      apply toss
      intro a _
      rw [h,fee_false (fun h => valid h.2.1),zero_mul]
  · rw [fee_false good,zero_mul]
    apply toss
    intro w _
    apply toss
    intro a _
    rw [h,fee_false (fun h => good h.1),zero_mul]


theorem order (f : F → F → F → (Fin 5 → F) → (Fin n → F) → Word → Law Status)
    (u : uniform p) (x : Word → BBS.Response F n) (C : Prop) (k : Cost)
    (h : ∀ a b c d r w, probability (f a b c d r w) Predicates.pass =
      fee (C ∧ decode (F:=F) w ≠ 0 ∧ nonzero ((a,b,c,d,r)+x w)) * k) :
    probability (do let a ← p
                    let b ← p
                    let c ← p
                    let d ← vector p 5
                    let r ← vector p n
                    let w ← word
                    f a b c d r w) Predicates.pass =
      fee C * (probability word (fun w => decode (F:=F) w ≠ 0) * (s^(8+n)*k)) := by
  let g := fun t : BBS.Response F n => f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  refine Eq.trans ?_ (before p g u x C k (fun t w => h _ _ _ _ _ w))
  simp only [masks,bind_assoc,pure_bind,g]

end CredProofs.Security.Honest.Responses
