-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayFullJoint
import DeviceBinding.SharpReplayPadCost
import DeviceBinding.SharpBridgePublicPrice

/-! Conditional cost of the uncapped public counter sampler on three
fixed prior cells. The extra words are independent of the prior. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun.Pad
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding MeasureTheory ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

variable (old : Fin 3 → Option FieldWord)

theorem nonempty_iff : (occupied old).Nonempty ↔ ∃ i, (old i).isSome := by
  simp [Finset.Nonempty,occupied]

theorem full_cost (u : Words) :
    fullCost old u = if accept old u then longCount old else 1 := by
  unfold fullCost capCost accept
  split <;> rfl

theorem long_iff : 4 < longCount old ↔ (occupied old).Nonempty := by
  have large : 4 < Fintype.card FieldWord := by rw [Fintype.card_fin]; decide
  unfold longCount
  split
  next h => exact iff_of_true (large.trans_le (Nat.le_add_right _ _)) h
  next h => exact iff_of_false (by decide) h

noncomputable def excess : ℝ≥0∞ :=
  ((longCount old - 1 : ℕ) : ℝ≥0∞) * price old

theorem full_mean :
    Session.average ($ᵗ Words) (fun u => (fullCost old u : ℝ≥0∞)) = 1 + excess old := by
  let : MeasurableSpace Words := ⊤
  let E := {u | accept old u}
  have eq (u : Words) : (fullCost old u : ℝ≥0∞) =
      1 + E.indicator (fun _ => ((longCount old - 1 : ℕ) : ℝ≥0∞)) u := by
    rw [full_cost]
    by_cases h : accept old u
    · have ge : 1 ≤ longCount old := by
        have pos : 1 ≤ Fintype.card FieldWord := Fintype.card_pos
        unfold longCount
        split
        · exact pos.trans (Nat.le_add_right _ _)
        · decide
      rw [ite_eq_left h,Set.indicator_of_mem (show u ∈ E from h)]
      exact_mod_cast (Nat.add_sub_of_le ge).symm
    · rw [ite_eq_right h,Set.indicator_of_notMem (show u ∉ E from h),add_zero,Nat.cast_one]
  unfold Session.average
  simp_rw [eq]
  rw [lintegral_add_left Measurable.of_discrete,
    lintegral_indicator_const MeasurableSet.of_discrete,excess,← price_words,
    prEvent_eq_evalDist_of_discrete]
  simp [E]

theorem full_tail :
    Pr{let u ← $ᵗ Words}[4 < fullCost old u] =
      if (occupied old).Nonempty then price old else 0 := by
  split
  next hit =>
    rw [← price_words]
    refine prEvent_congr _ _ _ (fun u => ?_)
    rw [full_cost]
    split
    next ok => exact iff_of_true ((long_iff old).mpr hit) ok
    next no => exact iff_of_false (by decide) no
  next clear =>
    rw [prEvent_eq_zero_iff]
    intro u _
    rw [full_cost]
    split
    · exact mt (long_iff old).mp clear
    · decide

end DeviceBinding.SharpDate.Replay.HonestRun.Pad

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding MeasureTheory ENNReal
open Replay.HonestRun

set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

variable {Raw : Type} (P : ProbComp (Ordinary Raw)) (hash : Digest)

noncomputable def tailCharge (v : Ordinary Raw) : ℝ≥0∞ :=
  match priceInputs hash v with
  | none => 0
  | some old => if (Pad.occupied old).Nonempty then Pad.price old else 0

noncomputable def extraRuns (v : Ordinary Raw) : ℝ≥0∞ :=
  match priceInputs hash v with
  | none => 0
  | some old => Pad.excess old

local notation "Cost" => publicCost fullCost hash
local notation "Joint" => (P >>= withPrice Cost)

theorem public_exact :
    Pr{let z ← Joint}[4 < z.2] = Session.average P (tailCharge hash) := by
  let : MeasurableSpace (Ordinary Raw) := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete,Session.average]
  apply lintegral_congr_ae
  apply ae_evalDist_of_forall_mem_support
  intro v _
  dsimp only
  rw [withPrice,prEvent_map,publicCost,tailCharge]
  cases priceInputs hash v with
  | none => simp
  | some old =>
    rw [prEvent_map]
    exact Pad.full_tail old

theorem tail_charge_le (v : Ordinary Raw) :
    tailCharge hash v ≤
      {z | contactBit hash z}.indicator (fun _ => (Fintype.card FieldWord : ℝ≥0∞)⁻¹) v := by
  have contact (old) (eq : priceInputs hash v = some old) (hit : (Pad.occupied old).Nonempty) :
      contactBit hash v := by
    obtain ⟨j,hj⟩ := (Pad.nonempty_iff old).mp hit
    unfold contactBit
    unfold priceInputs at eq
    dsimp only at eq ⊢
    split at eq
    next n o hn ho =>
      have E := Option.some.inj eq
      rw [← E] at hj
      rw [hn,ho]
      exact decide_eq_true ⟨j,hj⟩
    next => contradiction
  unfold tailCharge
  cases h : priceInputs hash v with
  | none => exact zero_le
  | some old =>
    dsimp only
    split
    next hit =>
      rw [Set.indicator_of_mem (show v ∈ {z | contactBit hash z} from contact old h hit)]
      simpa only [one_div] using Pad.price_bound old ((Pad.nonempty_iff old).mp hit)
    next => exact zero_le

theorem public_tail :
    Pr{let z ← Joint}[4 < z.2] ≤
      Pr{let v ← P}[contactBit hash v] / Fintype.card FieldWord := by
  let : MeasurableSpace (Ordinary Raw) := ⊤
  rw [public_exact,Session.average,div_eq_mul_inv,prEvent_eq_evalDist_of_discrete,
    mul_comm,← lintegral_indicator_const MeasurableSet.of_discrete]
  exact lintegral_mono (tail_charge_le hash)

theorem public_mean : expRuns Joint = 1 + Session.average P (extraRuns hash) := by
  let : MeasurableSpace (Ordinary Raw) := ⊤
  have conditional (v : Ordinary Raw) :
      expectedCalls (withPrice Cost v) = 1 + extraRuns hash v := by
    rw [withPrice,publicCost,extraRuns]
    cases priceInputs hash v with
    | none => simp
    | some old =>
      let : MeasurableSpace Replay.Words := ⊤
      rw [expectedCalls_eq_lintegral_counter,Functor.map_map,Functor.map_map,
        lintegral_evalDist_map_of_discrete]
      exact Pad.full_mean old
  rw [expRuns_eq_expectedCalls,expectedCalls_bind,Session.average]
  simp_rw [conditional]
  rw [lintegral_add_left Measurable.of_discrete]
  simp

end DeviceBinding.SharpDate.Bridge
