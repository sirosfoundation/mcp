-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Basis

/-!
# P1.1 Evaluating coefficient functions over the received elements

`evalV u B` is linear in `u` (`evalVLin`, so sums, differences and scalar multiples commute with
it), depends only on `u` below `B.length` (`evalV_congr`), and agrees with VCV-io's `evaluate`
on explanation lists (`evaluate_eq_evalV`, `evaluate_toList`). `isRelation_toList`: a
coefficient function that is nonzero below `B.length` and evaluates to `0` gives an explicit
relation.
-/

namespace Agm

open GroupModel.Interaction

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

@[simp] theorem evalV_nil (u : ℕ → F) : evalV u ([] : List G) = 0 := by
  simp [evalV]

theorem evalV_cons (u : ℕ → F) (g : G) (B : List G) :
    evalV u (g :: B) = u 0 • g + evalV (fun k => u (k + 1)) B := by
  simp [evalV, List.mapIdx_cons]

theorem evalV_add (u v : ℕ → F) (B : List G) : evalV (u + v) B = evalV u B + evalV v B := by
  induction B generalizing u v with
  | nil => simp
  | cons g B ih =>
      rw [evalV_cons, evalV_cons, evalV_cons,
        show (fun k => (u + v) (k + 1)) = (fun k => u (k + 1)) + (fun k => v (k + 1)) from rfl,
        ih, Pi.add_apply, add_smul]
      abel

theorem evalV_smul (a : F) (u : ℕ → F) (B : List G) : evalV (a • u) B = a • evalV u B := by
  induction B generalizing u with
  | nil => simp
  | cons g B ih =>
      rw [evalV_cons, evalV_cons,
        show (fun k => (a • u) (k + 1)) = a • (fun k => u (k + 1)) from rfl, ih, Pi.smul_apply,
        smul_eq_mul, mul_smul, smul_add]

/-- `evalV · B` as a linear map. -/
def evalVLin (B : List G) : (ℕ → F) →ₗ[F] G where
  toFun u := evalV u B
  map_add' u v := evalV_add u v B
  map_smul' a u := evalV_smul a u B

@[simp] theorem evalVLin_apply (B : List G) (u : ℕ → F) : evalVLin B u = evalV u B := rfl

theorem evalV_sub (u v : ℕ → F) (B : List G) : evalV (u - v) B = evalV u B - evalV v B :=
  map_sub (evalVLin B) u v

theorem evalV_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → F) (B : List G) :
    evalV (∑ l ∈ s, f l) B = ∑ l ∈ s, evalV (f l) B :=
  map_sum (evalVLin B) f s

/-- `evalV` reads `u` only below `B.length`. -/
theorem evalV_congr (u u' : ℕ → F) (B : List G) (h : ∀ k < B.length, u k = u' k) :
    evalV u B = evalV u' B := by
  induction B generalizing u u' with
  | nil => simp
  | cons g B ih =>
      rw [evalV_cons, evalV_cons, h 0 (by simp),
        ih _ _ fun k hk => h (k + 1) (by simp; omega)]

theorem evaluate_eq_evalV (v : List F) (B : List G) : evaluate v B = evalV (vecOf v) B := by
  simp [evaluate, evalV, vecOf, List.getD_eq_getElem?_getD]

theorem evaluate_toList (u : ℕ → F) (B : List G) :
    evaluate (toList u B.length) B = evalV u B := by
  rw [evaluate_eq_evalV]
  apply evalV_congr
  intro k hk
  simp [vecOf, toList, List.getD_eq_getElem?_getD, hk]

/-- A coefficient function, nonzero somewhere below `B.length`, that evaluates to `0`, gives an
explicit relation. -/
theorem isRelation_toList (u : ℕ → F) (B : List G) (hnz : ∃ k < B.length, u k ≠ 0)
    (h0 : evalV u B = 0) : IsRelation B (toList u B.length) := by
  obtain ⟨k, hk, hu⟩ := hnz
  refine ⟨⟨u k, ?_, hu⟩, by simp [toList], by rw [evaluate_toList, h0]⟩
  exact List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩

theorem evalV_zero (B : List G) : evalV (0 : ℕ → F) B = 0 := map_zero (evalVLin B)

/-- A coefficient function vanishing from `n` on evaluates the same over `B.take n` and `B`. -/
theorem evalV_take (u : ℕ → F) (B : List G) (n : ℕ) (h : ∀ k, n ≤ k → u k = 0) :
    evalV u (B.take n) = evalV u B := by
  induction B generalizing u n with
  | nil => simp
  | cons g B ih =>
      cases n with
      | zero =>
          rw [List.take_zero, evalV_nil, evalV_cons, h 0 le_rfl, zero_smul, zero_add,
            evalV_congr _ 0 B fun k _ => h (k + 1) (Nat.zero_le _), evalV_zero]
      | succ n =>
          rw [List.take_succ_cons, evalV_cons, evalV_cons,
            ih (fun k => u (k + 1)) n fun k hk => h (k + 1) (by omega)]

/-- A relation among a prefix of the received elements is a relation among all of them. -/
theorem isRelation_of_take (B : List G) (n : ℕ) (v : List F) (h : IsRelation (B.take n) v) :
    IsRelation B v := by
  obtain ⟨hnz, hlen, hev⟩ := h
  refine ⟨hnz, hlen.trans (List.length_take_le' _ _), ?_⟩
  rw [evaluate_eq_evalV] at hev ⊢
  rw [← evalV_take _ B n fun k hk => ?_]
  · exact hev
  · have : v.length ≤ k := hlen.trans ((List.length_take_le _ _).trans hk)
    simp [vecOf, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

end Agm
