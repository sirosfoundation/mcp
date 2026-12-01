-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.TreeM.Collect

/-!
The expected cost of sampling distinct children. Weighted by the centre's success
probability, the total expected cost after choosing a centre is at most the success
quota times the total child cost on its line.
-/

open ENNReal

namespace Socket

variable {Chal : Type} [DecidableEq Chal]

/-- Expected cost of successive uniform draws until the success quota or the pool is
exhausted. `h` and `fail` give the two outcome probabilities for a draw, and `cost`
is its unconditional expected cost. -/
noncomputable def collectCost (h fail cost : Chal → ℝ≥0∞) (r : ℕ) (s : Finset Chal) :
    ℝ≥0∞ :=
  match r with
  | 0 => 0
  | r + 1 => (s.card : ℝ≥0∞)⁻¹ * ∑ z ∈ s.attach,
      (cost z + h z * collectCost h fail cost r (s.erase z) +
        fail z * collectCost h fail cost (r + 1) (s.erase z))
termination_by s.card
decreasing_by
  all_goals exact Finset.card_lt_card (Finset.erase_ssubset z.2)

@[simp] theorem collectCost_zero (h fail cost : Chal → ℝ≥0∞) (s : Finset Chal) :
    collectCost h fail cost 0 s = 0 := by
  rw [collectCost]

theorem collectCost_succ (h fail cost : Chal → ℝ≥0∞) (r : ℕ) (s : Finset Chal) :
    collectCost h fail cost (r + 1) s = (s.card : ℝ≥0∞)⁻¹ * ∑ z ∈ s,
      (cost z + h z * collectCost h fail cost r (s.erase z) +
        fail z * collectCost h fail cost (r + 1) (s.erase z)) := by
  rw [collectCost, Finset.sum_attach s (fun z => cost z + h z * collectCost h fail cost r (s.erase z) +
    fail z * collectCost h fail cost (r + 1) (s.erase z))]

@[simp] theorem collectCost_empty (h fail cost : Chal → ℝ≥0∞) (r : ℕ) :
    collectCost h fail cost r ∅ = 0 := by
  cases r with
  | zero => simp
  | succ r => rw [collectCost_succ]; simp

private theorem sum_erase_swap {β : Type} [AddCommMonoid β] (s : Finset Chal) (f : Chal → Chal → β) :
    ∑ x ∈ s, ∑ z ∈ s.erase x, f x z = ∑ z ∈ s, ∑ x ∈ s.erase z, f x z := by
  classical
  have erase_eq_filter (x : Chal) : s.erase x = s.filter (· ≠ x) := by
    ext z
    simp [and_comm]
  simp only [erase_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [ne_comm]

/-- Sum over every possible centre in a fixed line, charging collection only when its
centre's run succeeds. The quota bounds that weighted sum by the total child cost. -/
theorem weighted_collectCost_le (h fail cost : Chal → ℝ≥0∞)
    (hs : ∀ x, h x + fail x = 1) (r : ℕ) (s : Finset Chal) :
    ∑ x ∈ s, h x * collectCost h fail cost r (s.erase x) ≤
      (r : ℝ≥0∞) * ∑ x ∈ s, cost x := by
  induction hcard : s.card using Nat.strong_induction_on generalizing s r with
  | ind n ih =>
    cases r with
    | zero => simp
    | succ r =>
      by_cases hn : n ≤ 1
      · have hempty (x : Chal) (hx : x ∈ s) : s.erase x = ∅ := by
          apply Finset.card_eq_zero.mp
          rw [Finset.card_erase_of_mem hx, hcard]
          omega
        calc
          (∑ x ∈ s, h x * collectCost h fail cost (r + 1) (s.erase x)) = 0 :=
            Finset.sum_eq_zero fun x hx => by simp [hempty x hx]
          _ ≤ _ := zero_le
      · let d : ℝ≥0∞ := ((n - 1 : ℕ) : ℝ≥0∞)
        have hd_zero : d ≠ 0 := by
          change ((n - 1 : ℕ) : ℝ≥0∞) ≠ ((0 : ℕ) : ℝ≥0∞)
          exact_mod_cast (show n - 1 ≠ 0 by omega)
        have hd_top : d ≠ ⊤ := by simp [d]
        have hcard_erase (x : Chal) (hx : x ∈ s) : ((s.erase x).card : ℝ≥0∞) = d := by
          rw [Finset.card_erase_of_mem hx, hcard]
        have hrec (z : Chal) (hz : z ∈ s) (k : ℕ) :
            ∑ x ∈ s.erase z, h x * collectCost h fail cost k ((s.erase z).erase x) ≤
              (k : ℝ≥0∞) * ∑ x ∈ s.erase z, cost x := by
          apply ih (s.erase z).card
          · rw [← hcard]
            exact Finset.card_lt_card (Finset.erase_ssubset hz)
          · rfl
        calc
          _ = d⁻¹ * ∑ x ∈ s, ∑ z ∈ s.erase x,
                h x * (cost z + h z * collectCost h fail cost r ((s.erase x).erase z) +
                  fail z * collectCost h fail cost (r + 1) ((s.erase x).erase z)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [collectCost_succ, hcard_erase x hx, ← Finset.mul_sum]
                ac_rfl
          _ = d⁻¹ * ∑ z ∈ s, ∑ x ∈ s.erase z,
                ((h x * cost z + h z * (h x * collectCost h fail cost r ((s.erase z).erase x))) +
                  fail z * (h x * collectCost h fail cost (r + 1) ((s.erase z).erase x))) := by
                rw [sum_erase_swap]
                congr 1
                refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
                have he : (s.erase x).erase z = (s.erase z).erase x := by
                  ext u
                  simp only [Finset.mem_erase]
                  tauto
                rw [he]
                ring
          _ ≤ d⁻¹ * ∑ z ∈ s,
                ((∑ x ∈ s.erase z, h x * cost z) +
                  h z * ((r : ℝ≥0∞) * ∑ x ∈ s.erase z, cost x) +
                  fail z * (((r + 1 : ℕ) : ℝ≥0∞) * ∑ x ∈ s.erase z, cost x)) := by
                refine mul_le_mul_right (Finset.sum_le_sum fun z hz => ?_) _
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
                exact add_le_add (add_le_add le_rfl (mul_le_mul_right (hrec z hz r) _))
                  (mul_le_mul_right (hrec z hz (r + 1)) _)
          _ = d⁻¹ * ∑ z ∈ s,
                ((h z + fail z) * (((r + 1 : ℕ) : ℝ≥0∞) * ∑ x ∈ s.erase z, cost x)) := by
                congr 1
                simp only [Finset.sum_add_distrib]
                rw [sum_erase_swap s (fun z x => h x * cost z)]
                simp only [← Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun z _ => ?_
                push_cast
                ring
          _ = ((r + 1 : ℕ) : ℝ≥0∞) * ∑ z ∈ s, cost z := by
                simp only [hs, one_mul, ← Finset.mul_sum]
                rw [sum_erase_swap s (fun _ x => cost x)]
                have hsum : ∑ x ∈ s, ∑ _z ∈ s.erase x, cost x =
                    d * ∑ x ∈ s, cost x := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x hx => ?_
                  rw [Finset.sum_const, nsmul_eq_mul, hcard_erase x hx]
                rw [hsum]
                calc
                  _ = (d * d⁻¹) * (((r + 1 : ℕ) : ℝ≥0∞) * ∑ z ∈ s, cost z) := by ac_rfl
                  _ = _ := by rw [ENNReal.mul_inv_cancel hd_zero hd_top, one_mul]

end Socket
