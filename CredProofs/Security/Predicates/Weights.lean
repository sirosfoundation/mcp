import CredProofs.Lemmas.Algebra
import CredProofs.Schemes.Date

/-! App. C. Positive binary weights including the final truncated interval. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Predicates.Weights
open OracleComp ENNReal Schemes Primitives

open Schemes.Date

theorem limit {n w : Nat} (size : n+1 = Nat.size w) :
    2^n ≤ w ∧ w < 2^n * 2 := by
  constructor
  · apply Nat.lt_size.mp
    omega
  · rw [← pow_succ]
    exact Nat.size_le.mp size.ge

theorem binary_sum (n : Nat) : (∑ i : Fin n, 2^i.val : Nat) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,pow_succ]
    omega

theorem total {n w : Nat} (size : n+1 = Nat.size w) : ∑ i, weights n w i = w := by
  have bound := (limit size).1
  have h := binary_sum n
  rw [Fin.sum_univ_castSucc]
  simp only [weights, Fin.snoc_castSucc, Fin.snoc_last]
  omega

private theorem binaryValue (n v : ℕ) (h : v < 2 ^ n) :
    (∑ i : Fin n, 2 ^ i.val * (if v.testBit i.val then 1 else 0)) = v := by
  induction n generalizing v with
  | zero =>
    have hv : v = 0 := by simpa using h
    simp [hv]
  | succ n ih =>
    have hq : v / 2 < 2 ^ n := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    have hshift (i : ℕ) : v.testBit (i + 1) = (v / 2).testBit i := by
      have hs := Nat.testBit_shiftRight (i := 1) (j := i) v
      rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.add_comm] at hs
      exact hs.symm
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, hshift, pow_succ', mul_assoc]
    rw [← Finset.mul_sum, ih (v / 2) hq]
    change (if v.testBit 0 then 1 else 0) + 2 * (v / 2) = v
    simp only [Nat.testBit_zero, decide_eq_true_eq]
    have hmod := Nat.mod_lt v (by decide : 0 < 2)
    have hdiv := Nat.div_add_mod v 2
    split <;> omega
theorem digits_value {n w v : Nat} (size : n+1 = Nat.size w) (hv : v ≤ w) :
    (∑ i, weights n w i * (if digits n w v i then 1 else 0)) = v := by
  obtain ⟨hl,hh⟩ := limit size
  have rest : (if decide (2^n ≤ v) then v - (w - 2^n + 1) else v) < 2^n := by
    simp only [decide_eq_true_eq]
    split <;> omega
  rw [Fin.sum_univ_castSucc]
  simp only [weights, digits, Fin.snoc_castSucc, Fin.snoc_last]
  rw [binaryValue _ _ rest]
  simp only [decide_eq_true_eq]
  split <;> simp only [mul_zero,mul_one] <;> omega

end CredProofs.Security.Predicates.Weights
