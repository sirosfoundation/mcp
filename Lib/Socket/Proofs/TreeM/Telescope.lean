-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.TreeM.Step
import ToMathlib.Data.ENNReal.Gauss

/-!
# P6.7 (XT′) The success of a proof's root node

* `telescope`: the steps `ε L ≤ δ_ρ·P + (1 − δ_ρ)·ε (ρ :: L)` over a list give
  `ε [] ≤ (1 − Π_ρ (1 − δ_ρ))·P + Π_ρ (1 − δ_ρ)·ε L` (the affine recursion of Attema, Fehr and
  Klooß; VCV-io's `ENNReal.one_sub_one_sub_mul_one_sub_eq_add_one_sub_mul`);
* `fail_le`: with `step_le` for the proof's rounds, the accepted centres whose root node has no
  `NodeOK` weigh at most `(1 − Π_ρ (1 − δ_ρ))·P`.
-/

open OracleComp OracleSpec Rewinding ENNReal

namespace Socket

open Star

theorem prod_one_sub_le_one {β : Type} (δ : β → ℝ≥0∞) :
    ∀ L : List β, (L.map fun ρ => 1 - δ ρ).prod ≤ 1
  | [] => by simp
  | ρ :: L => by
      simp only [List.map_cons, List.prod_cons]
      exact mul_le_one' tsub_le_self (prod_one_sub_le_one δ L)

/-- **Telescoping.** -/
theorem telescope {β : Type} (P : ℝ≥0∞) (δ : β → ℝ≥0∞) (ε : List β → ℝ≥0∞) (S : β → Prop)
    (hδ : ∀ ρ, δ ρ ≤ 1) (hstep : ∀ ρ L, S ρ → ε L ≤ δ ρ * P + (1 - δ ρ) * ε (ρ :: L)) :
    ∀ L : List β, (∀ ρ ∈ L, S ρ) →
      ε [] ≤ (1 - (L.map fun ρ => 1 - δ ρ).prod) * P + (L.map fun ρ => 1 - δ ρ).prod * ε L
  | [], _ => by simp
  | ρ :: L, hL => by
      have ih := telescope P δ ε S hδ hstep L fun ρ' h => hL ρ' (List.mem_cons_of_mem _ h)
      set pr := (L.map fun ρ => 1 - δ ρ).prod with hprdef
      have hpr : pr ≤ 1 := prod_one_sub_le_one δ L
      have key : (1 - pr) + pr * δ ρ = 1 - (1 - δ ρ) * pr := by
        have h := ENNReal.one_sub_one_sub_mul_one_sub_eq_add_one_sub_mul
          (a := 1 - pr) (b := δ ρ) tsub_le_self (hδ ρ)
        rw [ENNReal.sub_sub_cancel one_ne_top hpr] at h
        rw [← h, mul_comm]
      calc ε [] ≤ (1 - pr) * P + pr * ε L := ih
        _ ≤ (1 - pr) * P + pr * (δ ρ * P + (1 - δ ρ) * ε (ρ :: L)) := by
            gcongr
            exact hstep ρ L (hL ρ List.mem_cons_self)
        _ = ((1 - pr) + pr * δ ρ) * P + (1 - δ ρ) * pr * ε (ρ :: L) := by ring
        _ = _ := by
            rw [key]
            simp only [List.map_cons, List.prod_cons, hprdef]

variable {M : ℕ} {Chal : Type} [DecidableEq Chal] [Fintype Chal] {P : ℕ} {α : Type}
  (T : (Fin P → Chal) → α) (R₀ : List (RoundData M Chal)) (idx : Fin M → α → Option (Fin P))
  (ver : Fin M → α → Chal → Bool)

/-- A node's success implies its leaf's. -/
theorem NodeOK.base : ∀ {R : List (RoundData M Chal)} {c : Fin P → Chal},
    NodeOK T R₀ idx ver R c → NodeOK T R₀ idx ver [] c
  | [], _, h => h
  | _ :: _, _, h => NodeOK.base h.1

open Classical in
/-- **The failure of a proof's root node** on accepted centres. -/
theorem fail_le [Nonempty Chal] (acc : (Fin P → Chal) → Prop)
    (hacc : ∀ c, acc c → leafOK R₀ idx ver c (T c) = true) :
    ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ *
        (if acc c ∧ ¬ NodeOK T R₀ idx ver R₀ c then 1 else 0) ≤
      (1 - (R₀.map fun ρ => 1 - roundDelta (Chal := Chal) ρ).prod) * P := by
  set w := (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹
  set ε : List (RoundData M Chal) → ℝ≥0∞ :=
    fun L => ∑ c, w * (if NodeOK T R₀ idx ver L c then 1 else 0)
  have ht := telescope (P : ℝ≥0∞) roundDelta ε (· ∈ R₀) roundDelta_le_one
    (fun ρ L hρ => step_le T R₀ idx ver ρ hρ L) R₀ fun _ h => h
  set pr := (R₀.map fun ρ => 1 - roundDelta (Chal := Chal) ρ).prod
  have hpr : pr ≤ 1 := prod_one_sub_le_one _ R₀
  -- the leaf's success splits into the root's success and its failure
  have hsplit : ε [] = ε R₀ + ∑ c, w *
      (if NodeOK T R₀ idx ver [] c ∧ ¬ NodeOK T R₀ idx ver R₀ c then 1 else 0) := by
    simp only [ε, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h1 : NodeOK T R₀ idx ver R₀ c
    · simp [h1, NodeOK.base T R₀ idx ver h1]
    · simp [h1]
  have hfin : ε R₀ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑ _c : Fin P → Chal, w) ?_ ?_
    · simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_ne_top (natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by
        exact_mod_cast (Fintype.card_pos (α := Fin P → Chal)).ne'))
    · exact Finset.sum_le_sum fun c _ => by split_ifs <;> simp
  have hfail : ∑ c, w * (if NodeOK T R₀ idx ver [] c ∧ ¬ NodeOK T R₀ idx ver R₀ c then 1 else 0)
      ≤ (1 - pr) * P := by
    have h2 : ε R₀ + ∑ c, w * (if NodeOK T R₀ idx ver [] c ∧ ¬ NodeOK T R₀ idx ver R₀ c
        then 1 else 0) ≤ ε R₀ + (1 - pr) * P := by
      rw [← hsplit, add_comm]
      exact ht.trans (add_le_add_right (mul_le_of_le_one_left' hpr) _)
    exact (ENNReal.add_le_add_iff_left hfin).mp h2
  refine le_trans (Finset.sum_le_sum fun c _ => ?_) hfail
  gcongr
  split_ifs with h1 h2 h2 <;> simp
  exact h2 ⟨hacc c h1.1, h1.2⟩

end Socket
