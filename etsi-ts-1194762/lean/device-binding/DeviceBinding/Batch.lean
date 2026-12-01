-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.Transfer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Data.Fintype.BigOperators

/-! # Random batching of the linear checks in A.7.2.11.2

Fix the parsed proof and hence its two vectors of check differences. For
independently uniform weights the accepting fraction is the number of
accepting assignments divided by the size of their product space.
-/

namespace DeviceBinding.Batch

abbrev Weight := Fin (2 ^ 128)

variable {q n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

def evaluate (diff : Fin n → G) (weights : Fin n → Weight) : G :=
  ∑ i, ((weights i).val : ZMod q) • diff i

/-- For a false system of n+1 checks there are at most B^n accepting
assignments among B^(n+1), where B = 2^128. This counts all assignments,
including the zero vector of weights. -/
theorem accepting_count (prime : q.Prime) (hq : 2^128 ≤ q) (diff : Fin (n+1) → G)
    (j : Fin (n+1)) (hbad : diff j ≠ 0) :
    Nat.card {w : Fin (n+1) → Weight // evaluate (q := q) diff w = 0} ≤ (2^128)^n := by
  classical
  let restrict := fun w : {w : Fin (n+1) → Weight // evaluate (q := q) diff w = 0} =>
    fun i : Fin n => w.val (j.succAbove i)
  have hinj : Function.Injective restrict := by
    intro a b h
    have hoff : ∀ i, a.val (j.succAbove i) = b.val (j.succAbove i) :=
      fun i => congrFun h i
    have heq : evaluate (q := q) diff a.val = evaluate (q := q) diff b.val :=
      a.property.trans b.property.symm
    unfold evaluate at heq
    rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_succAbove (fun i => ((b.val i).val : ZMod q) • diff i) j] at heq
    simp only [hoff, add_left_inj] at heq
    have hj : a.val j = b.val j := by
      by_contra hn
      have hu := challengeDiff_isUnit prime ((b.val j).isLt.trans_le hq)
        ((a.val j).isLt.trans_le hq) (fun h => hn (Fin.ext h.symm))
      exact hbad (hu.smul_eq_zero.mp (by rw [sub_smul, heq, sub_self]))
    exact Subtype.ext (funext ((Fin.forall_iff_succAbove j).mpr ⟨hj, hoff⟩))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective restrict hinj

/-- Both groups in the annex support the injective embedding of 128-bit weights. -/
theorem weight_sizes : 2^128 ≤ blsOrder ∧ 2^128 ≤ tomOrder := by decide

private theorem scaled_count (prime : q.Prime) (hq : 2^128 ≤ q) (diff : Fin n → G)
    (hbad : ∃ j, diff j ≠ 0) :
    2^128 * Nat.card {w : Fin n → Weight // evaluate (q := q) diff w = 0} ≤
      Nat.card (Fin n → Weight) := by
  obtain ⟨j, hj⟩ := hbad
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    classical
    have h := Nat.mul_le_mul_left (2^128) (accepting_count prime hq diff j hj)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      pow_succ', Weight] using h

/-- For the actual two-sum check, B times the number of accepting joint
weight assignments is at most the total number when either system is false.
Consequently one invocation with independent uniform weights accepts a false
system with probability at most 2⁻¹²⁸, also when both groups have errors. -/
theorem batch_false_accept {m : ℕ} {G₁ T : Type*} [AddCommGroup G₁] [AddCommGroup T]
    [Module BLSScalar G₁] [Module TomScalar T] (blsPrime : blsOrder.Prime) (tomPrime : tomOrder.Prime)
    (bls : Fin n → G₁) (tom : Fin m → T) (bad : (∃ i, bls i ≠ 0) ∨ ∃ j, tom j ≠ 0) :
    2^128 * Nat.card {w : (Fin n → Weight) × (Fin m → Weight) //
      evaluate (q := blsOrder) bls w.1 = 0 ∧ evaluate (q := tomOrder) tom w.2 = 0} ≤
      Nat.card ((Fin n → Weight) × (Fin m → Weight)) := by
  classical
  let A := fun w => evaluate (q := blsOrder) bls w = 0
  let B := fun w => evaluate (q := tomOrder) tom w = 0
  rw [Nat.card_congr (Equiv.subtypeProdEquivProd (p := A) (q := B)), Nat.card_prod, Nat.card_prod]
  have ha := Nat.card_le_card_of_injective (@Subtype.val _ A) Subtype.val_injective
  have hb := Nat.card_le_card_of_injective (@Subtype.val _ B) Subtype.val_injective
  rcases bad with h | h
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (scaled_count blsPrime weight_sizes.1 bls h) hb
  · rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul ha (scaled_count tomPrime weight_sizes.2 tom h)

end DeviceBinding.Batch
