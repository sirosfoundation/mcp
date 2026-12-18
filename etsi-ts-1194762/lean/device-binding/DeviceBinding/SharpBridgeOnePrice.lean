-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgePublicTail

/-! A repeated lookup of one distinct address leaves at most one
occupied role on the subsequent ordered three-role packet. This makes
the generic tail bound an equality even with arbitrary read multiplicity. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Honest.Online Privacy.Sampled Keyed OracleComp OracleSpec
open Replay.HonestRun MeasureTheory ENNReal

set_option Elab.async false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 100000
set_option maxRecDepth 4000

variable {Raw : Type}

private theorem occupied_card (σ : Honest.Table)
    (thin : ∀ a b, (σ a).isSome → (σ b).isSome → a = b)
    (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest) (o : Packet) :
    (Pad.occupied (σ ∘ Honest.readQueries p d n hash o)).card ≤ 1 := by
  have eq : Honest.readQueries p d n hash o = Replay.key p d n hash o := by
    funext j
    fin_cases j <;> rfl
  rw [eq]
  apply Finset.card_le_one.mpr
  intro i hi j hj
  apply Replay.key_injective p d n hash o
  exact thin _ _ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

private theorem positive_charge (hash : Digest) (v : Ordinary Raw)
    (thin : ∀ a b, (v.1.2 a).isSome → (v.1.2 b).isSome → a = b)
    (hit : contactBit hash v) :
    tailCharge hash v = (Fintype.card FieldWord : ℝ≥0∞)⁻¹ := by
  let a := v.2.2.2.2
  unfold contactBit at hit
  unfold tailCharge priceInputs
  dsimp only at hit ⊢
  split at hit
  next n o hn ho =>
    let old := v.1.2 ∘ Honest.readQueries a.params a.request n hash o
    have pos : (Pad.occupied old).Nonempty :=
      (Pad.nonempty_iff old).mpr (of_decide_eq_true hit)
    have size : (Pad.occupied old).card = 1 :=
      le_antisymm (occupied_card v.1.2 thin a.params a.request n hash o) (Finset.card_pos.mpr pos)
    rw [hn,ho]
    change (if (Pad.occupied old).Nonempty then Pad.price old else 0) = _
    rw [ite_eq_left pos,Pad.price,size,pow_one]
  next => contradiction

theorem one_charge (hash : Digest) (v : Ordinary Raw)
    (thin : ∀ a b, (v.1.2 a).isSome → (v.1.2 b).isSome → a = b) :
    tailCharge hash v =
      {z | contactBit hash z}.indicator (fun _ => (Fintype.card FieldWord : ℝ≥0∞)⁻¹) v := by
  refine le_antisymm (tail_charge_le hash v) ?_
  by_cases hit : contactBit hash v
  · rw [Set.indicator_of_mem (show v ∈ {z | contactBit hash z} from hit),
      positive_charge hash v thin hit]
  · rw [Set.indicator_of_notMem (show v ∉ {z | contactBit hash z} from hit)]
    exact zero_le


end DeviceBinding.SharpDate.Bridge
