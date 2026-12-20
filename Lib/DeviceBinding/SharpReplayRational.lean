-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayQuotients

/-! Evaluable rational expressions for the eligible three-read trial.
All counts concern uniform distinct raw alternatives in the typed model. -/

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

private theorem divided (N m : ℕ) (large : 1 < N) :
    (N : ℝ≥0∞)⁻¹ * (1 - (m : ℝ≥0∞) / ((N-1 : ℕ) : ℝ≥0∞)) =
      ((N-(m+1) : ℕ) : ℝ≥0∞) / (pairDen N : ℝ≥0∞) := by
  have pos : ((N-1 : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show N-1 ≠ 0 by omega)
  have diff : N-(m+1) = N-1-m := by omega
  have e : (1 - (m : ℝ≥0∞) / ((N-1 : ℕ) : ℝ≥0∞)) =
      ((N-(m+1) : ℕ) : ℝ≥0∞) / ((N-1 : ℕ) : ℝ≥0∞) := by
    have cast : ((N-1-m : ℕ) : ℝ≥0∞) = ((N-1 : ℕ) : ℝ≥0∞) - m := by rw [ENNReal.natCast_sub]
    rw [diff,cast,ENNReal.sub_div (fun _ _ => pos),
      ENNReal.div_self pos (ENNReal.natCast_ne_top _)]
  rw [e,pairDen,Nat.cast_mul]
  have h := ENNReal.mul_div_mul_comm
    (a := 1) (b := ((N-(m+1) : ℕ) : ℝ≥0∞)) (c := (N : ℝ≥0∞)) (d := ((N-1 : ℕ) : ℝ≥0∞))
    (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))
  rw [one_mul,one_div] at h
  exact h.symm

private theorem fromCounts {C : Type} [Fintype C] {D : Type} [DecidableEq C] [DecidableEq D]
    (f : C → D) (N : ℕ) (m : C → ℕ) (total : ℕ)
    (card : Fintype.card C = N) (large : 1 < N)
    (fibres : ∀ a, (Finset.univ.filter (fun b => f b = f a)).card = m a + 1)
    (count : (∑ a, (N - (m a + 1))) = total) :
    (∑ a, (Fintype.card C : ℝ≥0∞)⁻¹ * (1 - fee f a)) =
      (total : ℝ≥0∞) / (pairDen N : ℝ≥0∞) := by
  rw [← count,Nat.cast_sum, ENNReal.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fee,others,Finset.card_erase_of_mem (by simp),fibres,Nat.add_sub_cancel,card]
  exact divided _ _ large

theorem onePass_closed :
    onePass = (pairNum (2^384) bbsScalarOrder : ℝ≥0∞) / (pairDen (2^384) : ℝ≥0∞) :=
  fromCounts scalarAnswer (2^384) (fun a => scalarMaxQuot (residueOf a))
    (pairNum (2^384) bbsScalarOrder) (Fintype.card_fin _) (by decide) scalar_fibre pair_count

theorem hitRate_closed :
    hitRate = ((pairNum (2^384) bbsScalarOrder : ℝ≥0∞) /
      (pairDen (2^384) : ℝ≥0∞))^3 := by
  exact cube.trans (congrArg (fun y : ℝ≥0∞ => y^3) onePass_closed)

theorem hitRate_pos : 0 < hitRate := by
  refine lt_of_lt_of_eq ?_ hitRate_closed.symm
  refine pos_iff_ne_zero.mpr (pow_ne_zero 3 (ENNReal.div_pos ?_ (ENNReal.natCast_ne_top _)).ne')
  exact_mod_cast (show pairNum (2^384) bbsScalarOrder ≠ 0 by decide)

end HonestRun
end DeviceBinding.SharpDate.Replay
