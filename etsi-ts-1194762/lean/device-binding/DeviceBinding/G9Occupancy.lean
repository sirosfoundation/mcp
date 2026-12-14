-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicFourLoss

open OracleComp OracleSpec ENNReal
open scoped Classical
namespace DeviceBinding.Occupancy

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
noncomputable section

/-! Finite table counts. A different set of successful values is allowed
at each cell. The moment bound uses a swap with one independent word. -/
variable {D W : Type} [Fintype D] [DecidableEq D] [Fintype W]

def hits (s : D → Finset W) (f : D → W) : ℕ :=
  (Finset.univ.filter fun i => f i ∈ s i).card

private theorem desc_mono {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    a.descFactorial k ≤ b.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h k) ih

private theorem desc_lower {a b k : ℕ} (h : b + k ≤ a) :
    b^k ≤ a.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.descFactorial_succ]
    exact Nat.mul_le_mul (by omega) (ih (by omega))

omit [Fintype W] in
private theorem swap_le (s : D → Finset W) (f : D → W) (i : D) (w : W) :
    hits s (Function.update f i w) - 1 ≤ hits s f := by
  let old := Finset.univ.filter fun j => f j ∈ s j
  have sub : (Finset.univ.filter fun j => Function.update f i w j ∈ s j) ⊆ insert i old := by
    intro j h
    by_cases hj : j = i
    · exact Finset.mem_insert.mpr (.inl hj)
    · apply Finset.mem_insert.mpr
      right
      simpa only [Finset.mem_filter,Function.update_of_ne hj,old] using h
  exact Nat.sub_le_iff_le_add.mpr ((Finset.card_le_card sub).trans (Finset.card_insert_le i old))

private theorem moment_cell (s : D → Finset W) (i : D) (k : ℕ) :
    Fintype.card W * (∑ f : D → W, if f i ∈ s i then (hits s f - 1).descFactorial k else 0) ≤
      (s i).card * ∑ f : D → W, (hits s f).descFactorial k := by
  let exchange := fun p : (D → W) × W => (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive exchange := by
    rintro ⟨f,w⟩
    simp [exchange]
  let weight := fun p : (D → W) × W =>
    if p.1 i ∈ s i then (hits s p.1 - 1).descFactorial k else 0
  calc
    _ = ∑ p, weight p := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      simp [weight]
    _ = ∑ p, weight (exchange p) := (Equiv.sum_comp (inv.toPerm exchange) weight).symm
    _ ≤ ∑ p : (D → W) × W, if p.2 ∈ s i then (hits s p.1).descFactorial k else 0 := by
      apply Finset.sum_le_sum
      rintro ⟨f,w⟩ _
      simp only [weight,exchange,Function.update_self]
      split
      · exact desc_mono (swap_le s f i w) k
      · exact le_rfl
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.sum_filter]
      have eq : Finset.univ.filter (fun w => w ∈ s i) = s i := by ext; simp
      simp [eq]

omit [DecidableEq D] [Fintype W] in
private theorem moment_row (s : D → Finset W) (f : D → W) (k : ℕ) :
    (hits s f).descFactorial (k+1) =
      ∑ i, if f i ∈ s i then (hits s f - 1).descFactorial k else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  change _ = hits s f * _
  cases hits s f with
  | zero => simp
  | succ m => rw [Nat.succ_descFactorial_succ, Nat.succ_sub_one]

theorem factorial_moment [Nonempty W] (s : D → Finset W) (k U : ℕ)
    (mass : (∑ i, (s i).card) ≤ U * Fintype.card W) :
    (∑ f : D → W, (hits s f).descFactorial k) ≤ U^k * Fintype.card (D → W) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [moment_row]
    rw [Finset.sum_comm]
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := W))
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => moment_cell s i k).trans ?_
    rw [← Finset.sum_mul]
    refine (Nat.mul_le_mul mass ih).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ac_rfl)

/-- Probability at most 2^(-k) for a uniform table. This is a count
over the original random choices, with no conditioning on a transcript. -/
theorem rare [Nonempty W] (s : D → Finset W) (k U : ℕ) (pos : 0 < U)
    (mass : (∑ i, (s i).card) ≤ U * Fintype.card W) :
    2^k * (Finset.univ.filter fun f : D → W => 2*U + k ≤ hits s f).card ≤
      Fintype.card (D → W) := by
  let bad := Finset.univ.filter fun f : D → W => 2*U + k ≤ hits s f
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pos k)
  calc
    _ = ∑ _f ∈ bad, (2*U)^k := by
      rw [Finset.sum_const,smul_eq_mul,mul_pow]
      change _ = (Finset.univ.filter fun f : D → W => 2*U + k ≤ hits s f).card * _
      rw [← Nat.mul_assoc, Nat.mul_comm (U^k) (2^k), Nat.mul_comm]
    _ ≤ ∑ f ∈ bad, (hits s f).descFactorial k := by
      exact Finset.sum_le_sum fun f hf => desc_lower (Finset.mem_filter.mp hf).2
    _ ≤ ∑ f : D → W, (hits s f).descFactorial k := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := factorial_moment s k U mass

end
end DeviceBinding.Occupancy
