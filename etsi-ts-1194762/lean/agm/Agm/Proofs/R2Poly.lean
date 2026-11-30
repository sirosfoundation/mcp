-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Bbs.KeyRec

/-!
# P5.9 The key-recovery polynomial

`keyPoly_cons`: `keyPoly (r :: recs) = (X + e_r)·keyPoly recs + v_{A_r}·Π_recs (X + e)`. Hence
`keyPoly_eval` (at a point where no `x + e_j` vanishes it is `Π_j (x + e_j)` times the
`P1`-coordinate `v_{P1} + Σ_j v_{A_j}/(x + e_j)`), `keyPoly_zero` (with distinct `e_j` it vanishes
only if all its coefficients do: evaluate at `−e_r`) and `mem_roots_keyPoly`.
-/

namespace Agm.Bbs
open Polynomial

variable {F : Type} [Field F]

/-- `Π_j (X + e_j)`. -/
noncomputable def recProd (recs : List (ℕ × F)) : F[X] := (recs.map fun q => X + C q.2).prod

theorem keyPoly_nil (iP1 : ℕ) (v : List F) : keyPoly iP1 v [] = C (v.getD iP1 0) := by
  simp [keyPoly]

theorem keyPoly_cons (iP1 : ℕ) (v : List F) (r : ℕ × F) (recs : List (ℕ × F)) :
    keyPoly iP1 v (r :: recs) =
      (X + C r.2) * keyPoly iP1 v recs + C (v.getD r.1 0) * recProd recs := by
  simp only [keyPoly, recProd, List.map_cons, List.prod_cons, List.mapIdx_cons, List.sum_cons,
    List.eraseIdx_cons_zero]
  have : (List.mapIdx (fun i p => C (v.getD p.1 0) *
      (((r :: recs).eraseIdx (i + 1)).map fun q => X + C q.2).prod) recs) =
      (List.mapIdx (fun j p => (X + C r.2) * (C (v.getD p.1 0) *
        ((recs.eraseIdx j).map fun q => X + C q.2).prod)) recs) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_mapIdx, List.eraseIdx_cons_succ, List.map_cons, List.prod_cons]
    ring
  have h2 : (List.mapIdx (fun j p => (X + C r.2) * (C (v.getD p.1 0) *
      ((recs.eraseIdx j).map fun q => X + C q.2).prod)) recs) =
      (List.mapIdx (fun j p => C (v.getD p.1 0) *
        ((recs.eraseIdx j).map fun q => X + C q.2).prod) recs).map ((X + C r.2) * ·) := by
    apply List.ext_getElem (by simp)
    intro i h1 h3
    simp
  rw [this, h2, List.sum_map_mul_left]
  simp only [List.map_id']
  ring

theorem recProd_eval (x : F) (recs : List (ℕ × F)) :
    (recProd recs).eval x = (recs.map fun q => x + q.2).prod := by
  induction recs with
  | nil => simp [recProd]
  | cons r recs ih => simp only [recProd] at ih ⊢; simp [ih]

/-- At a point where no `x + e_j` vanishes, `keyPoly` is `Π_j (x + e_j)` times the `P1`-coordinate
`v_{P1} + Σ_j v_{A_j}·(x + e_j)⁻¹`. -/
theorem keyPoly_eval (iP1 : ℕ) (v : List F) (recs : List (ℕ × F)) (x : F)
    (h : ∀ q ∈ recs, x + q.2 ≠ 0) :
    (keyPoly iP1 v recs).eval x = (recs.map fun q => x + q.2).prod *
      (v.getD iP1 0 + (recs.map fun q => v.getD q.1 0 * (x + q.2)⁻¹).sum) := by
  induction recs with
  | nil => simp [keyPoly_nil]
  | cons r recs ih =>
      have hr := h r List.mem_cons_self
      rw [keyPoly_cons, eval_add, eval_mul, eval_mul, ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),
        recProd_eval]
      simp only [eval_add, eval_X, eval_C, List.map_cons, List.prod_cons, List.sum_cons]
      field_simp
      ring

/-- With distinct `e_j`, `keyPoly` vanishes only if all its coefficients `v_{P1}`, `v_{A_j}` do. -/
theorem keyPoly_zero (iP1 : ℕ) (v : List F) (recs : List (ℕ × F))
    (hd : (recs.map Prod.snd).Nodup) (h0 : keyPoly iP1 v recs = 0) :
    v.getD iP1 0 = 0 ∧ ∀ q ∈ recs, v.getD q.1 0 = 0 := by
  induction recs with
  | nil =>
      rw [keyPoly_nil, C_eq_zero] at h0
      exact ⟨h0, by simp⟩
  | cons r recs ih =>
      rw [List.map_cons, List.nodup_cons] at hd
      rw [keyPoly_cons] at h0
      have he := congrArg (eval (-r.2)) h0
      simp only [eval_add, eval_mul, eval_X, eval_C, neg_add_cancel, zero_mul, zero_add,
        eval_zero, recProd_eval] at he
      have hP : (recs.map fun q => -r.2 + q.2).prod ≠ 0 := by
        rw [Ne, List.prod_eq_zero_iff]
        intro hm
        obtain ⟨q, hq, hq0⟩ := List.mem_map.mp hm
        exact hd.1 (List.mem_map.mpr ⟨q, hq, by linear_combination hq0⟩)
      have hv : v.getD r.1 0 = 0 := (mul_eq_zero.mp he).resolve_right hP
      rw [hv, C_0, zero_mul, add_zero] at h0
      have hK : keyPoly iP1 v recs = 0 := (mul_eq_zero.mp h0).resolve_left (X_add_C_ne_zero r.2)
      obtain ⟨h1, h2⟩ := ih hd.2 hK
      exact ⟨h1, fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ hv) (h2 q)⟩

/-- **The key is a root of `keyPoly`**, when the `P1`-coordinate vanishes, the `e_j` are distinct
and some coefficient is nonzero. -/
theorem mem_roots_keyPoly [DecidableEq F] (iP1 : ℕ) (v : List F) (recs : List (ℕ × F)) (x : F)
    (hd : (recs.map Prod.snd).Nodup) (hx : ∀ q ∈ recs, x + q.2 ≠ 0)
    (hS : v.getD iP1 0 + (recs.map fun q => v.getD q.1 0 * (x + q.2)⁻¹).sum = 0)
    (hnz : v.getD iP1 0 ≠ 0 ∨ ∃ q ∈ recs, v.getD q.1 0 ≠ 0) :
    x ∈ (keyPoly iP1 v recs).roots.toFinset := by
  rw [Multiset.mem_toFinset, mem_roots]
  · rw [IsRoot, keyPoly_eval iP1 v recs x hx, hS, mul_zero]
  · intro h0
    obtain ⟨h1, h2⟩ := keyPoly_zero iP1 v recs hd h0
    rcases hnz with h | ⟨q, hq, h⟩
    · exact h h1
    · exact h (h2 q hq)

end Agm.Bbs
