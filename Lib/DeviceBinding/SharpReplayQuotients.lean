-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayCube

/-! Counting ordered distinct words whose scalar residues differ.
The numerator and denominator use integer division and remainder only. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

namespace HonestRun
open Rewinding

open SharedShaXmd

def pairNum (N p : ℕ) : ℕ :=
  let q := N / p
  let r := N % p
  r * ((q+1) * (N-(q+1))) + (p-r) * (q * (N-q))

def pairDen (N : ℕ) := N * (N-1)

private theorem classes (N p : ℕ) (large : p ≤ N) (hp : 0 < p) (y : Fin p) :
    (N-1-y.val) / p + 1 = if y.val < N%p then N/p+1 else N/p := by
  have E := Nat.mod_add_div N p
  rw [Nat.mul_comm] at E
  have lt := Nat.mod_lt N hp
  have yb := y.isLt
  have pos := Nat.div_pos large hp
  split
  · have eq : (N-1-y.val)/p = N/p := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul,Nat.one_mul]
        omega
    rw [eq]
  · have eq : (N-1-y.val)/p = N/p-1 := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.sub_mul,Nat.one_mul]
        omega
      · rw [Nat.sub_add_cancel pos]
        omega
    rw [eq,Nat.sub_add_cancel pos]

theorem residue_size (y : BbsResidue) :
    scalarMaxQuot y + 1 = if y.val < 2^384%bbsScalarOrder then
      2^384/bbsScalarOrder+1 else 2^384/bbsScalarOrder :=
  classes (2^384) bbsScalarOrder (by decide) (by decide) y

private theorem sum_classes {N p : ℕ} (hp : 0 < p) (count : Fin p → ℕ)
    (size : ∀ y, count y = if y.val < N%p then N/p+1 else N/p) :
    (∑ y, count y * (N-count y)) = pairNum N p := by
  let cut : Fin p := ⟨N%p,Nat.mod_lt _ hp⟩
  have low : (Finset.univ.filter (fun y : Fin p => y.val < N%p)).card = N%p := by
    have eq : (Finset.univ.filter (fun y : Fin p => y.val < N%p)) = Finset.Iio cut := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
      rfl
    rw [eq,Fin.card_Iio]
  have high : (Finset.univ.filter (fun y : Fin p => ¬ y.val < N%p)).card = p-N%p := by
    have e := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun y : Fin p => y.val < N%p)
    rw [low,Finset.card_fin] at e
    omega
  calc
    _ = ∑ y : Fin p, if y.val < N%p then (N/p+1) * (N-(N/p+1)) else N/p * (N-N/p) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [size]
      split <;> rfl
    _ = _ := by
      rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const,low,high,smul_eq_mul,smul_eq_mul]
      rfl

theorem pair_count :
    (∑ a : FieldWord, (2^384 - (scalarMaxQuot (residueOf a)+1))) =
      pairNum (2^384) bbsScalarOrder := by
  rw [← Fintype.sum_fiberwise residueOf]
  refine Eq.trans ?_ (sum_classes (N := 2^384) (p := bbsScalarOrder)
    (by decide) (fun y => scalarMaxQuot y + 1) residue_size)
  refine Finset.sum_congr rfl fun y _ => ?_
  have card : Fintype.card {a // residueOf a = y} = scalarMaxQuot y + 1 := by
    rw [← Fintype.card_congr (scalarQuotEquiv y),Fintype.card_fin]
  calc
    _ = ∑ _a : {a // residueOf a = y}, (2^384 - (scalarMaxQuot y+1)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [a.property]
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,card,smul_eq_mul]

end HonestRun
end DeviceBinding.SharpDate.Replay
