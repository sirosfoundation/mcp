-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Table.Counted

/-!
# 3.2 One proof's round on a table

Against a table `T` with VCV-io's counter (`coins + counted T`):
* `poolRound_counted`: proof `i`'s pool round at position `j` is a `ProbComp.drawUntil` over
  `pool (c j)` accepting the good values (`goodX`), returning the first witness and adding the
  number of draws;
* its consequences: a returned pair `(x, a)` has `x ≠ c j`, `a = T (update c j x)` and proof `i`
  good at `j` with `x` (`poolRound_sound`); the round succeeds exactly when the pool holds a good
  value (`poolRound_isSome`); its expected number of draws is at most
  `N / (good values in the pool + 1)` (`expectedCalls_poolRound_le`).
-/

open OracleComp OracleSpec Rewinding ENNReal

namespace Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] {P m' : ℕ} {α : Type}

variable (T : (Fin P → Chal) → α) (idx : Fin m' → α → Option (Fin P))
  (ver : Fin m' → α → Chal → Bool)

/-- The witness of value `x` at position `j` for proof `i` around `c`: the rerun output, when
proof `i` is good at `j` with `x`. -/
def witness (i : Fin m') (c : Fin P → Chal) (j : Fin P) (x : Chal) : Option (Chal × α) :=
  if idx i (T (Function.update c j x)) = some j ∧ ver i (T (Function.update c j x)) x = true
  then some (x, T (Function.update c j x)) else none

/-- Proof `i` is good at `j` with value `x`, around `c`. -/
def goodX (i : Fin m') (c : Fin P → Chal) (j : Fin P) (x : Chal) : Bool :=
  (witness T idx ver i c j x).isSome

/-- **The counted law of a pool round.** -/
theorem poolRound_counted (i : Fin m') (c : Fin P → Chal) (j : Fin P) (n : ℕ) :
    (simulateQ (coins (S := ℕ) + counted T) (poolRound idx ver i c j)).run n =
      (fun d => ((d.filterMap (witness T idx ver i c j)).head?, n + d.length)) <$>
        ProbComp.drawUntil (goodX T idx ver i c j) 1 (pool (c j)) := by
  have hchild : child idx ver i c j = keyChild (fun x => Function.update c j x)
      (fun x a => if idx i a = some j ∧ ver i a x = true then some (x, a) else none) := rfl
  rw [poolRound, simulateQ_map, StateT.run_map, hchild,
    collectChildren_counted_table T _ _ (pool (c j)).length 1 _ rfl n, Functor.map_map]
  rfl

theorem mem_pool {x x₀ : Chal} : x ∈ pool x₀ ↔ x ≠ x₀ := by
  simp [pool]

theorem length_pool_add_one (x₀ : Chal) : (pool x₀).length + 1 = Fintype.card Chal := by
  have h : 0 < Fintype.card Chal := Fintype.card_pos_iff.mpr ⟨x₀⟩
  simp [pool, Finset.card_erase_of_mem]
  omega

theorem countP_pool (f : Chal → Bool) (x₀ : Chal) :
    (pool x₀).countP f = ((Finset.univ.erase x₀).filter fun x => f x = true).card := by
  have h : (pool x₀).countP f = (pool x₀).countP (fun a => decide (f a = true)) := by simp
  rw [h, pool, ← Multiset.coe_countP, Finset.coe_toList, Multiset.countP_eq_card_filter]
  rfl

/-- A returned pair of a pool round is a good rerun at a new value. -/
theorem poolRound_sound (i : Fin m') (c : Fin P → Chal) (j : Fin P) {n : ℕ}
    {z : Option (Chal × α) × ℕ}
    (hz : z ∈ support ((simulateQ (coins (S := ℕ) + counted T) (poolRound idx ver i c j)).run n))
    {x : Chal} {a : α} (hxa : z.1 = some (x, a)) :
    x ≠ c j ∧ a = T (Function.update c j x) ∧ idx i a = some j ∧ ver i a x = true := by
  rw [poolRound_counted, support_map] at hz
  obtain ⟨d, hd, rfl⟩ := hz
  have hmem : (x, a) ∈ d.filterMap (witness T idx ver i c j) := List.mem_of_mem_head? hxa
  obtain ⟨y, hy, hw⟩ := List.mem_filterMap.mp hmem
  have hyp := ProbComp.mem_of_mem_support_drawUntil _ _ 1 _ rfl d hd y hy
  unfold witness at hw
  split_ifs at hw with hg
  cases hw
  exact ⟨mem_pool.mp hyp, rfl, hg.1, hg.2⟩

/-- A pool round succeeds exactly when the pool holds a good value. -/
theorem poolRound_isSome (i : Fin m') (c : Fin P → Chal) (j : Fin P) {n : ℕ}
    {z : Option (Chal × α) × ℕ}
    (hz : z ∈ support ((simulateQ (coins (S := ℕ) + counted T) (poolRound idx ver i c j)).run n)) :
    z.1.isSome = decide (1 ≤ (pool (c j)).countP (goodX T idx ver i c j)) := by
  rw [poolRound_counted, support_map] at hz
  obtain ⟨d, hd, rfl⟩ := hz
  have hc := ProbComp.countP_of_mem_support_drawUntil _ _ 1 _ rfl d hd
  have key : (d.filterMap (witness T idx ver i c j)).head?.isSome = true ↔
      0 < d.countP (goodX T idx ver i c j) := by
    rw [List.countP_pos_iff, Option.isSome_iff_ne_none, ne_eq, List.head?_eq_none_iff,
      List.filterMap_eq_nil_iff]
    simp [goodX, Option.isSome_iff_ne_none]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, key, hc]
  omega

/-- The expected number of draws of a pool round. -/
theorem expectedCalls_poolRound_le (i : Fin m') (c : Fin P → Chal) (j : Fin P) :
    expectedCalls ((simulateQ (coins (S := ℕ) + counted T) (poolRound idx ver i c j)).run 0) ≤
      (Fintype.card Chal : ℝ≥0∞) / ((pool (c j)).countP (goodX T idx ver i c j) + 1) := by
  rw [expectedCalls_eq_lintegral_counter, poolRound_counted, Functor.map_map]
  simp only [Nat.zero_add]
  have h := ProbComp.lintegral_evalDist_length_drawUntil_le (goodX T idx ver i c j) 1 (pool (c j))
  rw [Nat.cast_one, one_mul] at h
  have hl : ((pool (c j)).length : ℝ≥0∞) + 1 = Fintype.card Chal := by
    exact_mod_cast length_pool_add_one (c j)
  rw [hl] at h
  exact h

end Star
