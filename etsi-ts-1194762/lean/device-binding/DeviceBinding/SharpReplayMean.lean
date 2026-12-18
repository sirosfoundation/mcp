-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgePublicTail

/-! A cached slot can cause the long branch of the public counter,
but each such branch requires agreement at every cached slot.
This bounds expected complete executions, without a time bound. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun.Pad
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (old : Fin 3 → Option FieldWord)

theorem excess_fresh (h : ¬ (occupied old).Nonempty) : excess old = 3 := by
  rw [excess,longCount,dite_eq_right h,price,Finset.not_nonempty_iff_eq_empty.mp h]
  norm_num

theorem excess_hit (h : (occupied old).Nonempty) :
    excess old ≤ 1 + 1 / Fintype.card FieldWord := by
  have tight : longCount old - 1 ≤ Fintype.card FieldWord + 1 := by
    rw [longCount,dite_eq_left h]
    have bound := ((occupied old).min' h).isLt
    omega
  calc
    _ ≤ ((Fintype.card FieldWord : ℝ≥0∞) + 1) * (1 / Fintype.card FieldWord) := by
      exact mul_le_mul' (by exact_mod_cast tight) (price_bound old ((nonempty_iff old).mp h))
    _ = _ := by
      rw [add_mul,one_mul,one_div,ENNReal.mul_inv_cancel
        (by exact_mod_cast Fintype.card_pos.ne') (ENNReal.natCast_ne_top _)]

theorem excess_le : excess old ≤ 3 := by
  by_cases hit : (occupied old).Nonempty
  · have one : (1 : ℝ≥0∞) ≤ Fintype.card FieldWord := by
      exact_mod_cast Fintype.card_pos (α := FieldWord)
    have small : (1 : ℝ≥0∞) / Fintype.card FieldWord ≤ 1 := by
      simpa only [one_div,inv_one] using (ENNReal.inv_le_inv.mpr one)
    exact (excess_hit old hit).trans ((add_le_add le_rfl small).trans (by norm_num))
  · exact (excess_fresh old hit).le

theorem full_mean_fresh (h : ¬ (occupied old).Nonempty) :
    Session.average ($ᵗ Words) (fun u => (fullCost old u : ℝ≥0∞)) = 4 := by
  rw [full_mean,excess_fresh old h]
  norm_num

theorem full_mean_hit (h : (occupied old).Nonempty) :
    Session.average ($ᵗ Words) (fun u => (fullCost old u : ℝ≥0∞)) ≤
      2 + 1 / Fintype.card FieldWord := by
  rw [full_mean]
  refine (add_le_add le_rfl (excess_hit old h)).trans ?_
  rw [← add_assoc,one_add_one_eq_two]

end DeviceBinding.SharpDate.Replay.HonestRun.Pad

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec ENNReal
open Replay.HonestRun
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {Raw : Type} (P : ProbComp (Ordinary Raw)) (hash : Digest)
local notation "Cost" => publicCost fullCost hash
local notation "Joint" => (P >>= withPrice Cost)

theorem public_cost_mean (v : Ordinary Raw) :
    expRuns (withPrice Cost v) = 1 + extraRuns hash v := by
  have law := public_mean (pure v) hash
  simpa only [pure_bind,Session.average,evalDist_pure,MeasureTheory.lintegral_dirac] using law

theorem stopped_mean (v : Ordinary Raw) (stop : priceInputs hash v = none) :
    expRuns (withPrice Cost v) = 1 := by
  simp [public_cost_mean,extraRuns,stop]

theorem public_mean_hit
    (hit : ∀ v ∈ support P, ∀ old, priceInputs hash v = some old → (Pad.occupied old).Nonempty) :
    expRuns Joint ≤ 2 + 1 / Fintype.card FieldWord := by
  rw [public_mean,← one_add_one_eq_two,add_assoc]
  refine add_le_add le_rfl (Session.average_le _ _ (fun v hv => ?_))
  unfold extraRuns
  cases h : priceInputs hash v with
  | none => exact zero_le
  | some old => exact Pad.excess_hit old (hit v hv old h)

theorem public_mean_le : expRuns Joint ≤ 4 := by
  rw [public_mean]
  have bound : Session.average P (extraRuns hash) ≤ 3 := by
    refine Session.average_le _ _ (fun v _ => ?_)
    unfold extraRuns
    cases priceInputs hash v with
    | none => exact zero_le
    | some old => exact Pad.excess_le old
  exact (add_le_add le_rfl bound).trans (by norm_num)

end DeviceBinding.SharpDate.Bridge
