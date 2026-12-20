-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.EvalV

/-!
# P3.0 Shared bookkeeping for the instances

- `sum_list_range`, `sum_fin_getF`: list sums over `List.range` and sums over `Fin n` as
  `Finset.range` sums;
- `sum_zip_map`, `map_range_getD`, `sum_map_filter`: zipped, indexed and filtered list sums;
- `getD_lt`, `getD_append_lt`, `getD_append_at`: reading entries of appended lists;
- `explainsAll_eval`, `explainsAll_zero`: what `ExplainsAll B E xs` says about `eAt E k`.
-/

namespace Agm

open Finset

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- `decide p = true` from `p`, for whatever instance the goal carries. -/
theorem decide_true_of {p : Prop} (inst : Decidable p) (h : p) : @decide p inst = true := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem getF_lt {α : Type} [Zero α] {n : ℕ} (v : Fin n → α) (k : ℕ) (h : k < n) :
    getF v k = v ⟨k, h⟩ := by
  simp [getF, h]

theorem getF_val {α : Type} [Zero α] {n : ℕ} (v : Fin n → α) (k : Fin n) : getF v k.val = v k := by
  simp [getF, k.isLt]

theorem sum_list_range {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, ih, Finset.sum_range_succ]

theorem sum_fin_getF {n : ℕ} (z : Fin n → F) (f : ℕ → G) :
    ∑ l : Fin n, z l • f l.val = ∑ l ∈ range n, getF z l • f l := by
  rw [← Fin.sum_univ_eq_sum_range (fun l => getF z l • f l) n]
  simp [getF_val]

theorem getD_lt {α : Type} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_append_lt {α : Type} (l₁ l₂ : List α) (d : α) (i : ℕ) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_at {α : Type} (l₁ l₂ : List α) (d : α) (k : ℕ) (h : l₁.length = k) (i : ℕ) :
    (l₁ ++ l₂).getD (k + i) d = l₂.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    show k + i - l₁.length = i by omega]

theorem map_range_getD {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact getD_lt _ _ _ h2

theorem sum_zip_map {α β M : Type} [AddCommMonoid M] (l1 : List α) (l2 : List β) (d1 : α)
    (d2 : β) (g : α × β → M) (h : l1.length = l2.length) :
    ((l1.zip l2).map g).sum = ∑ i ∈ range l1.length, g (l1.getD i d1, l2.getD i d2) := by
  rw [← sum_list_range]
  congr 1
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_zip]
  rw [getD_lt _ _ _ h2, getD_lt _ _ _ (h ▸ h2)]

theorem sum_map_filter {α M : Type} [AddCommMonoid M] (l : List α) (p : α → Bool) (g : α → M) :
    ((l.filter p).map g).sum = (l.map fun x => if p x then g x else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      by_cases hp : p a <;> simp [hp, ih]

/-- Explained elements: the explanation at position `k` evaluates to the element there. -/
theorem explainsAll_eval {B : List G} {E : List (List F)} {xs : List G} (h : ExplainsAll B E xs) :
    ∀ k, k < xs.length → evalV (eAt E k) B = xs.getD k 0 := by
  induction h with
  | nil => intro k hk; simp at hk
  | @cons g v xs E hr _ ih =>
      intro k hk
      cases k with
      | zero => simp [eAt, ← evaluate_eq_evalV, hr.2]
      | succ k => simpa [eAt] using ih k (by simpa using hk)

/-- Explanations vanish beyond the received elements. -/
theorem explainsAll_zero {B : List G} {E : List (List F)} {xs : List G} (h : ExplainsAll B E xs) :
    ∀ k i, B.length ≤ i → eAt E k i = 0 := by
  induction h with
  | nil => intro k i _; simp [eAt, vecOf]
  | @cons g v xs E hr _ ih =>
      intro k i hi
      cases k with
      | zero =>
          simp only [eAt, vecOf, List.getD_cons_zero]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (hr.1 ▸ hi)]
      | succ k => simpa [eAt] using ih k i hi

end Agm
