-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.TreeM.Count

/-!
# P6.6 (XT′) The success of a node: one round, averaged

For a round `ρ` of the proof (`ρ ∈ R₀`) and the rounds `R`, with `δ = min(need, N)/N` and the
uniform weight `w = 1/|Fin P → Chal|`:

`Σ_c w·[NodeOK R c] ≤ δ·P + (1 − δ)·Σ_c w·[NodeOK (ρ :: R) c]` (`step_le`).

* `NodeOK.leafOK`: a node's table with `NodeOK` is accepted, so it has a position for `ρ`;
* `line_count`: on the line through `c` in direction `j`, a value `x` of the line's good set
  (`update c j x` keeps `ρ` at `j` and has `NodeOK R`) has `NodeOK (ρ :: R)` exactly when the good
  set has more than `need` values;
* `pos_le`: the bound at one position `j` (`line_ineq`, `Star.sum_sum_update`).
-/

open OracleComp OracleSpec Rewinding ENNReal

namespace Socket

open Star

variable {M : ℕ} {Chal : Type} [DecidableEq Chal] [Fintype Chal] {P : ℕ} {α : Type}
  (T : (Fin P → Chal) → α) (R₀ : List (RoundData M Chal)) (idx : Fin M → α → Option (Fin P))
  (ver : Fin M → α → Chal → Bool)

/-- `δ = min(need, N)/N` of a round. -/
noncomputable def roundDelta (ρ : RoundData M Chal) : ℝ≥0∞ :=
  ((min ρ.need (Fintype.card Chal) : ℕ) : ℝ≥0∞) / Fintype.card Chal

omit [DecidableEq Chal] in
theorem roundDelta_le_one (ρ : RoundData M Chal) : roundDelta (Chal := Chal) ρ ≤ 1 := by
  rw [roundDelta]
  by_cases h0 : Fintype.card Chal = 0
  · simp [h0]
  · rw [ENNReal.div_le_iff (by exact_mod_cast h0) (natCast_ne_top _), one_mul]
    exact_mod_cast min_le_right _ _

/-- A table with `NodeOK` is accepted. -/
theorem NodeOK.leafOK : ∀ {R : List (RoundData M Chal)} {c : Fin P → Chal},
    NodeOK T R₀ idx ver R c → leafOK R₀ idx ver c (T c) = true
  | [], _, h => h
  | _ :: _, _, h => NodeOK.leafOK h.1

omit [DecidableEq Chal] [Fintype Chal] in
/-- An accepted table has a position for every round of the proof. -/
theorem leafOK_pos {ρ : RoundData M Chal} (hρ : ρ ∈ R₀) {c : Fin P → Chal}
    (h : leafOK R₀ idx ver c (T c) = true) : ∃ j, idx ρ.entry (T c) = some j := by
  simp only [leafOK, List.all_eq_true] at h
  have := h ρ hρ
  cases hj : idx ρ.entry (T c) with
  | none => simp [hj] at this
  | some j => exact ⟨j, rfl⟩

open Classical in
/-- **The line count.** -/
theorem line_count (ρ : RoundData M Chal) (R : List (RoundData M Chal)) (c : Fin P → Chal)
    (j : Fin P) (x : Chal)
    (hx : idx ρ.entry (T (Function.update c j x)) = some j ∧
      NodeOK T R₀ idx ver R (Function.update c j x)) :
    NodeOK T R₀ idx ver (ρ :: R) (Function.update c j x) ↔
      ρ.need < (Finset.univ.filter fun y => idx ρ.entry (T (Function.update c j y)) = some j ∧
        NodeOK T R₀ idx ver R (Function.update c j y)).card := by
  have hcount : (pool x).countP (fun y => decide
      (idx ρ.entry (T (Function.update (Function.update c j x) j y)) = some j ∧
        NodeOK T R₀ idx ver R (Function.update (Function.update c j x) j y))) + 1 =
      (Finset.univ.filter fun y => idx ρ.entry (T (Function.update c j y)) = some j ∧
        NodeOK T R₀ idx ver R (Function.update c j y)).card := by
    simp only [Function.update_idem]
    rw [countP_pool]
    simp only [decide_eq_true_eq]
    rw [Finset.filter_erase, Finset.card_erase_of_mem (by simpa using hx)]
    have : 0 < (Finset.univ.filter fun y => idx ρ.entry (T (Function.update c j y)) = some j ∧
        NodeOK T R₀ idx ver R (Function.update c j y)).card :=
      Finset.card_pos.mpr ⟨x, by simpa using hx⟩
    omega
  simp only [NodeOK]
  constructor
  · rintro ⟨-, j', hj', hle⟩
    rw [hx.1, Option.some.injEq] at hj'
    subst hj'
    simp only [Function.update_self] at hle
    omega
  · intro hlt
    refine ⟨hx.2, j, hx.1, ?_⟩
    simp only [Function.update_self]
    omega

open Classical in
/-- **The bound at one position.** -/
theorem pos_le [Nonempty Chal] (ρ : RoundData M Chal) (R : List (RoundData M Chal)) (j : Fin P) :
    ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ *
        (if NodeOK T R₀ idx ver R c ∧ idx ρ.entry (T c) = some j then 1 else 0) ≤
      roundDelta ρ + (1 - roundDelta ρ) * ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ *
        (if NodeOK T R₀ idx ver (ρ :: R) c ∧ idx ρ.entry (T c) = some j then 1 else 0) := by
  set N := Fintype.card Chal with hNdef
  set K := Fintype.card (Fin P → Chal)
  have hN : 0 < N := Fintype.card_pos
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Fin P → Chal)).ne'
  set δ := roundDelta (Chal := Chal) ρ
  set A : (Fin P → Chal) → Prop := fun c => NodeOK T R₀ idx ver R c ∧ idx ρ.entry (T c) = some j
  set B : (Fin P → Chal) → Prop :=
    fun c => NodeOK T R₀ idx ver (ρ :: R) c ∧ idx ρ.entry (T c) = some j
  -- one line
  have hline : ∀ c, ∑ x, (if A (Function.update c j x) then (1 : ℝ≥0∞) else 0) ≤
      (min ρ.need N : ℕ) + (1 - δ) * ∑ x, (if B (Function.update c j x) then 1 else 0) := by
    intro c
    set G := Finset.univ.filter fun y => idx ρ.entry (T (Function.update c j y)) = some j ∧
      NodeOK T R₀ idx ver R (Function.update c j y)
    have hA : ∑ x, (if A (Function.update c j x) then (1 : ℝ≥0∞) else 0) = G.card := by
      rw [Finset.sum_boole]
      congr 2
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, A, and_comm]
    have hB : ∑ x, (if B (Function.update c j x) then (1 : ℝ≥0∞) else 0) =
        if ρ.need < G.card then (G.card : ℝ≥0∞) else 0 := by
      rw [Finset.sum_boole]
      split_ifs with hlt
      · congr 2
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, B]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h2, h1.1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(line_count T R₀ idx ver ρ R c j x ⟨h1, h2⟩).mpr hlt, h1⟩
      · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro x - ⟨h1, h2⟩
        exact hlt ((line_count T R₀ idx ver ρ R c j x ⟨h2, h1.1⟩).mp h1)
    rw [hA, hB]
    exact line_ineq G.card ρ.need N (by simpa using Finset.card_filter_le Finset.univ _) hN
  have hsum : (N : ℝ≥0∞) * ∑ c, (if A c then (1 : ℝ≥0∞) else 0) ≤
      K * (min ρ.need N : ℕ) + (1 - δ) * (N * ∑ c, (if B c then (1 : ℝ≥0∞) else 0)) := by
    rw [← sum_sum_update j, ← sum_sum_update j]
    calc _ ≤ ∑ c : Fin P → Chal, ((min ρ.need N : ℕ) +
          (1 - δ) * ∑ x, (if B (Function.update c j x) then (1 : ℝ≥0∞) else 0)) :=
          Finset.sum_le_sum fun c _ => hline c
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]
  have hδN : (N : ℝ≥0∞) * δ = (min ρ.need N : ℕ) := by
    simp only [δ, roundDelta, ← hNdef]
    exact ENNReal.mul_div_cancel hN0 (natCast_ne_top _)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine (ENNReal.mul_le_mul_iff_right hN0 (natCast_ne_top N)).mp ?_
  calc (N : ℝ≥0∞) * ((K : ℝ≥0∞)⁻¹ * ∑ c, (if A c then (1 : ℝ≥0∞) else 0)) =
        (K : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * ∑ c, (if A c then (1 : ℝ≥0∞) else 0)) := by ring
    _ ≤ (K : ℝ≥0∞)⁻¹ * (K * (min ρ.need N : ℕ) +
          (1 - δ) * (N * ∑ c, (if B c then (1 : ℝ≥0∞) else 0))) := by gcongr
    _ = (K : ℝ≥0∞)⁻¹ * K * (min ρ.need N : ℕ) +
          N * ((1 - δ) * ((K : ℝ≥0∞)⁻¹ * ∑ c, (if B c then (1 : ℝ≥0∞) else 0))) := by ring
    _ = _ := by
        rw [ENNReal.inv_mul_cancel hK0 (natCast_ne_top _), one_mul, mul_add, hδN]

open Classical in
/-- **One round, averaged.** -/
theorem step_le [Nonempty Chal] (ρ : RoundData M Chal) (hρ : ρ ∈ R₀) (R : List (RoundData M Chal)) :
    ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ * (if NodeOK T R₀ idx ver R c then 1 else 0) ≤
      roundDelta ρ * P + (1 - roundDelta ρ) * ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ *
        (if NodeOK T R₀ idx ver (ρ :: R) c then 1 else 0) := by
  set w := (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹
  have hsplit : ∀ (Q : (Fin P → Chal) → Prop), (∀ c, Q c → ∃ j, idx ρ.entry (T c) = some j) →
      ∀ c, (if Q c then (1 : ℝ≥0∞) else 0) =
        ∑ j, (if Q c ∧ idx ρ.entry (T c) = some j then 1 else 0) := by
    intro Q hQ c
    by_cases hq : Q c
    · obtain ⟨j0, hj0⟩ := hQ c hq
      simp only [hq, true_and, ite_true, hj0, Option.some.injEq]
      rw [Finset.sum_ite_eq Finset.univ j0]
      simp
    · simp [hq]
  have hA := hsplit (NodeOK T R₀ idx ver R)
    (fun c h => leafOK_pos T R₀ idx ver hρ (NodeOK.leafOK T R₀ idx ver h))
  have hB := hsplit (NodeOK T R₀ idx ver (ρ :: R)) (fun c h => ⟨h.2.choose, h.2.choose_spec.1⟩)
  calc ∑ c, w * (if NodeOK T R₀ idx ver R c then 1 else 0) =
        ∑ j : Fin P, ∑ c, w *
          (if NodeOK T R₀ idx ver R c ∧ idx ρ.entry (T c) = some j then 1 else 0) := by
        simp_rw [hA, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ j : Fin P, (roundDelta ρ + (1 - roundDelta ρ) * ∑ c, w *
        (if NodeOK T R₀ idx ver (ρ :: R) c ∧ idx ρ.entry (T c) = some j then 1 else 0)) :=
        Finset.sum_le_sum fun j _ => pos_le T R₀ idx ver ρ R j
    _ = roundDelta ρ * P + (1 - roundDelta ρ) * ∑ j : Fin P, ∑ c, w *
        (if NodeOK T R₀ idx ver (ρ :: R) c ∧ idx ρ.entry (T c) = some j then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_comm, ← Finset.mul_sum]
    _ = _ := by
        congr 2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hB c, Finset.mul_sum]

end Socket
