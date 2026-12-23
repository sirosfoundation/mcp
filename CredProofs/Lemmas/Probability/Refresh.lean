import CredProofs.Lemmas.Probability.Independent

/-! §V.D. Independently replace a single waiting draw. No future order of requests is fixed. -/
namespace CredProofs.Lemmas.Probability.Refresh
open OracleComp OracleSpec ENNReal MeasureTheory

open Independent
variable {n : ℕ} {R X : Type}

theorem replaceDraw (p : Fin n → ProbComp (R)) (i : Fin n)
    (q : ProbComp (R)) :
    (do let v ← independent n (X := fun _ => R) p
        (fun x => Function.update v i x) <$> q) =ᵈ
      independent n (X := fun _ => R) (Function.update p i q) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [draw_succ,bind_assoc,draw_succ]
    cases i using Fin.cases with
    | zero =>
      have f (a x : R) (v : Fin n → R) :
          Function.update (Fin.cases (motive := fun _ => R) a v) 0 x =
            Fin.cases (motive := fun _ => R) x v := by
        funext j
        cases j using Fin.cases <;> simp
      simp only [Function.update_self,Function.update_of_ne (Fin.succ_ne_zero _),
        bind_map_left,f]
      refine EvalDistEq.trans (EvalDistEq.bind_const _ _) ?_
      simp only [map_eq_bind_pure_comp,Function.comp_def]
      exact EvalDistEq.bind_bind_swap _ _ _
    | succ i =>
      have f (a x : R) (v : Fin n → R) :
          Function.update (Fin.cases (motive := fun _ => R) a v) i.succ x =
            Fin.cases (motive := fun _ => R) a (Function.update v i x) := by
        funext j
        cases j using Fin.cases with
        | zero => rw [Function.update_of_ne (Fin.succ_ne_zero i).symm,Fin.cases_zero,Fin.cases_zero]
        | succ j =>
          by_cases h : j = i
          · subst j; simp
          · simp [Function.update_of_ne (mt Fin.succ_inj.mp h),Function.update_of_ne h]
      have g : (fun j : Fin n => Function.update p i.succ q j.succ) =
          Function.update (fun j : Fin n => p j.succ) i q := by
        funext j
        by_cases h : j = i
        · subst j; simp
        · simp [Function.update_of_ne (mt Fin.succ_inj.mp h),Function.update_of_ne h]
      rw [g,Function.update_of_ne (Fin.succ_ne_zero i).symm]
      refine EvalDistEq.bind_right _ fun a => ?_
      have h := (ih (fun j => p j.succ) i).map (Fin.cases (motive := fun _ => R) a)
      rw [map_bind] at h
      simp only [bind_map_left,f,Functor.map_map] at *
      exact h

theorem replaceOne (p : Fin n → Law R) (i : Fin n) (q : Law R) (f : (Fin n → R) → Law X) :
    (do let v ← independent n (X := fun _ => R) p
        let r ← q
        f (Function.update v i r)) =ᵈ (independent n (X := fun _ => R) (Function.update p i q) >>= f) := by
  have E := (replaceDraw p i q).bind_left f
  simp only [bind_assoc,bind_map_left] at E
  exact E

end CredProofs.Lemmas.Probability.Refresh
