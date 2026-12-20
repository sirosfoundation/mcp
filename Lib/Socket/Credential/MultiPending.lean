-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.LocalParameters
import Socket.Credential.AdaptiveSession

/-! Independent replies for pending holders. The unused entries are pure
padding. An update lemma removes a selected reply without conditioning on a
future pattern of requests. -/
namespace Socket.Credential.MultiUser
open OracleComp OracleSpec ENNReal Independent
variable {n : ℕ} {M R Z : Type}
abbrev Roster (n : ℕ) (M : Type) := Fin n → Option M
abbrev Vault (n : ℕ) (R : Type) := Fin n → Option R

def coordinate (draw : M → ProbComp R) (m : Option M) : ProbComp (Option R) :=
  match m with
  | none => pure none
  | some x => some <$> draw x

def latent (draw : M → ProbComp R) (a : Roster n M) : ProbComp (Vault n R) :=
  packages (Y := fun _ => Option R) (fun i => coordinate draw (a i))

theorem replaceDraw (p : Fin n → ProbComp (Option R)) (i : Fin n)
    (q : ProbComp (Option R)) :
    (do let v ← packages (Y := fun _ => Option R) p
        (fun x => Function.update v i x) <$> q) =ᵈ
      packages (Y := fun _ => Option R) (Function.update p i q) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [packages,bind_assoc,packages]
    cases i using Fin.cases with
    | zero =>
      have f (a x : Option R) (v : Fin n → Option R) :
          Function.update (Fin.cons (α := fun _ => Option R) a v) 0 x =
            Fin.cons (α := fun _ => Option R) x v := by
        funext j
        cases j using Fin.cases <;> simp
      simp only [Function.update_self,Function.update_of_ne (Fin.succ_ne_zero _),
        bind_map_left,f]
      refine EvalDistEq.trans (EvalDistEq.bind_const _ _) ?_
      simp only [map_eq_bind_pure_comp,Function.comp_def]
      exact EvalDistEq.bind_bind_swap _ _ _
    | succ i =>
      have f (a x : Option R) (v : Fin n → Option R) :
          Function.update (Fin.cons (α := fun _ => Option R) a v) i.succ x =
            Fin.cons (α := fun _ => Option R) a (Function.update v i x) := by
        funext j
        cases j using Fin.cases with
        | zero => rw [Function.update_of_ne (Fin.succ_ne_zero i).symm,Fin.cons_zero,Fin.cons_zero]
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
      have h := (ih (fun j => p j.succ) i).map (Fin.cons (α := fun _ => Option R) a)
      rw [map_bind] at h
      simp only [bind_map_left,f,Functor.map_map] at *
      exact h


theorem replaceSlot (draw : M → ProbComp R) (a : Roster n M) (i : Fin n) (m : Option M)
    (f : Vault n R → ProbComp Z) :
    (do let v ← latent draw a
        let r ← coordinate draw m
        f (Function.update v i r)) =ᵈ (latent draw (Function.update a i m) >>= f) := by
  let p := fun j => coordinate draw (a j)
  have he : Function.update p i (coordinate draw m) =
      fun j => coordinate draw (Function.update a i m j) := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h,p]
  have h := replaceDraw p i (coordinate draw m)
  rw [he] at h
  have E := h.bind (f := f) (g := f) fun _ => EvalDistEq.rfl
  simp only [bind_assoc,bind_map_left] at E
  exact E

theorem revealSlot (draw : M → ProbComp R) (a : Roster n M) (i : Fin n) (m : M)
    (live : a i = some m) (f : Option R → Vault n R → ProbComp Z) :
    (do let v ← latent draw a
        f (v i) (Function.update v i none)) =ᵈ
      (do let r ← draw m
          let v ← latent draw (Function.update a i none)
          f (some r) v) := by
  have h := replaceSlot draw a i (some m) (fun v => f (v i) (Function.update v i none))
  rw [show Function.update a i (some m) = a from live ▸ Function.update_eq_self i a] at h
  refine h.symm.trans ?_
  simp only [coordinate,bind_map_left,Function.update_self,Function.update_idem]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun r => ?_
  simpa only [coordinate,pure_bind] using replaceSlot draw a i none (f (some r))

theorem emptyDraw (draw : M → ProbComp R) :
    latent draw (fun _ : Fin n => none) =ᵈ (pure (fun _ => none) : ProbComp (Vault n R)) := by
  induction n with
  | zero =>
    rw [latent,packages]
    have he : (fun i : Fin 0 => Fin.elim0 i : Vault 0 R) = (fun _ => none) := by
      funext i; exact Fin.elim0 i
    rw [he]
  | succ n ih =>
    rw [latent,packages]
    simp only [coordinate,pure_bind]
    have h := ih.map (Fin.cons (α := fun _ : Fin (n+1) => Option R) none)
    rw [map_pure] at h
    have he : (Fin.cons (α := fun _ : Fin (n+1) => Option R) none (fun _ => none)) =
        (fun _ => none) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he] at h
    exact h

end Socket.Credential.MultiUser
