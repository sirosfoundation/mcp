import CredProofs.Theory.Trees.Leaves

/-! App. D.C. The success of a node: one round. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding ENNReal

namespace Socket

open CredProofs.Model.Trees.Star

/-- **The per-line inequality.** -/
theorem line_ineq (a need N : ℕ) (ha : a ≤ N) (hN : 0 < N) :
    (a : ℝ≥0∞) ≤ (min need N : ℕ) +
      (1 - (min need N : ℕ) / (N : ℝ≥0∞)) * (if need < a then (a : ℝ≥0∞) else 0) := by
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := natCast_ne_top N
  split_ifs with hlt
  · have hm : min need N = need := min_eq_left (by omega)
    rw [hm]
    have h1 : (1 : ℝ≥0∞) - need / N = ((N - need : ℕ) : ℝ≥0∞) / N := by
      rw [ENNReal.natCast_sub, ENNReal.sub_div (fun _ _ => hN0), ENNReal.div_self hN0 hNt]
    rw [h1]
    have key : (a : ℝ≥0∞) * N ≤ (need + ((N - need : ℕ) : ℝ≥0∞) / N * a) * N := by
      rw [add_mul, mul_assoc, mul_comm (a : ℝ≥0∞), ← mul_assoc, ENNReal.div_mul_cancel hN0 hNt]
      have : N * a ≤ need * N + (N - need) * a := by
        have h2 : need * a ≤ need * N := Nat.mul_le_mul_left _ ha
        have h3 : (N - need) * a + need * a = N * a := by
          rw [← add_mul, Nat.sub_add_cancel (by omega)]
        nlinarith
      exact_mod_cast this
    exact (ENNReal.mul_le_mul_iff_left hN0 hNt).mp key
  · have : a ≤ min need N := le_min (by omega) ha
    rw [mul_zero, add_zero]
    exact_mod_cast this

end Socket

end CredProofs.Model.Trees
