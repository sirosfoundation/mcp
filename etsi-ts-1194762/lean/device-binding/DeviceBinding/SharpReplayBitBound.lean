-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeTallyStep

/-! Pointwise loss for the public sibling indicator at any supplied
triple of original words. The positional alternatives exclude the
original raw word at each slot. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
set_option exponentiation.threshold 1024
set_option maxHeartbeats 220000
set_option Elab.async false
set_option maxRecDepth 8192

open ENNReal

private theorem step (x y z : ℝ≥0∞) (h : 1 ≤ y + z) :
    1 ≤ (1-x) * y + (x+z) := by
  calc
    _ ≤ (1 - x) + x := le_tsub_add
    _ = (1 - x) * 1 + x := by rw [mul_one]
    _ ≤ (1 - x) * (y+z) + x := add_le_add (mul_le_mul' le_rfl h) le_rfl
    _ ≤ (1 - x) * y + z + x := by
      rw [mul_add]
      exact add_le_add (add_le_add le_rfl ((mul_le_mul' tsub_le_self le_rfl).trans
        (one_mul _).le)) le_rfl
    _ = _ := by ac_rfl

private theorem miss_three (P : ProbComp Bool) (f : Fin 3 → ℝ≥0∞) (bound : ℝ≥0∞)
    (rate : Pr{let b ← P}[b = true] = ∏ i : Fin 3, (1 - f i)) (small : ∀ i, f i ≤ bound) :
    Pr{let b ← P}[b = false] ≤ 3 * bound := by
  have neg : Pr{let b ← P}[b = false] = 1 - Pr{let b ← P}[b = true] := by
    rw [← prEvent_not_eq_one_sub]
    exact prEvent_congr _ _ _ (fun b => by cases b <;> simp)
  have pay : 1 - (∏ i : Fin 3, (1 - f i)) ≤ ∑ i, f i := by
    rw [tsub_le_iff_right,add_comm,Fin.prod_univ_three,Fin.sum_univ_three,
      mul_assoc,add_assoc (f 0)]
    exact step (f 0) _ _ (step (f 1) _ _ le_tsub_add)
  rw [neg,rate]
  refine pay.trans ((Finset.sum_le_sum (fun i _ => small i)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_rfl

theorem returnBit_miss_le (a : Words) :
    Pr{let b ← returnBit a}[b = false] ≤ 3 * maximum :=
  miss_three (returnBit a) (fun i => fee scalarAnswer (a i)) maximum
    (returnBit_rate a) (fun i => fee_le (a i))

end DeviceBinding.SharpDate.Replay.HonestRun

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket OracleComp OracleSpec
open Replay.HonestRun
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (limit : Option ℕ) (old : Fin 3 → Option FieldWord) (a : Replay.Words)

theorem bitAt_miss_le (fresh : ∀ i, old i = none) (budget : 3 ≤ limit.getD 3) :
    Pr{let b ← bitAt limit old a}[b = false] ≤ 3 * maximum := by
  simpa only [bitAt,ite_eq_left (And.intro fresh budget)] using returnBit_miss_le a

theorem bitAt_blocked (off : ¬ ((∀ i, old i = none) ∧ 3 ≤ limit.getD 3)) :
    Pr{let b ← bitAt limit old a}[b = true] = 0 := by
  rw [bitAt,ite_eq_right off]
  simp

end DeviceBinding.SharpDate.Bridge
