-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmPointwise

/-! # Exact observable difference of the two three-slot BBS attempts

The probability of reaching PM multiplies the extra loss. The
first two cells remain visible even on an additional PM refusal. -/

namespace DeviceBinding.BbsDatePm.Config
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
variable {L N U k : ℕ} {Msg : Type} (C : Config L N k Msg)
  (p : C.toConfig.Single U) (w : Witness BLSScalar BlsG1 U N)
local notation "Mask" => Pseudonym.Openings BLSScalar k
local notation "PairView" => BbsDate.Decorated (BbsDate.Packet L N Msg)
local notation "Triple" => Decorated (Packet L N k Msg)
open BbsDate.Config.Single
local notation "Coins₂" => BbsDate.Config.Single.Coins N
local notation "Result₃" => View L N k Msg
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "B" => BbsDate.setting (C.toConfig.ports e) C.toConfig.check
local notation "V" => setting (C.ports e) C.check

open Credential.Session MeasureTheory
variable (h : 1 ≤ k)
local notation "Input" => Coins₂ × BbsDate.Config.Single.Result L N Msg

variable (op : C.pm.scopePoint ≠ 0) (τ : State)
local notation "P" => prefixRun C p w (Prod.fst τ)
local notation "F" => C.lastSlot p w (Prod.snd τ) ($ᵗ Mask)
local notation "G" => C.lastSlot p w (Prod.snd τ) (C.directMasks h)
local notation "D" => C.attempt p w (C.directMasks h) τ
local notation "Std" => C.attempt p w ($ᵗ Mask) τ

include op
theorem direct_abort :
    Pr{let z ← D}[z.1 = none] = Pr{let z ← p.wallet w τ.1}[z.1 = none] := by
  have key := C.forget p w τ.1
  rw [map_eq_bind_pure_comp] at key
  rw [← key]
  change Pr{let z ← (P) >>= (G)}[z.1 = none] = _
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum]
  refine tsum_congr fun u => ?_
  rw [(C.pointwise p w h op τ.2 u).2.2]
  rfl

theorem abort_extra :
    Pr{let z ← Std}[z.1 = none] =
      Pr{let z ← D}[z.1 = none] + Credential.Session.average P penalty := by
  let : MeasurableSpace (Coins N × Result L N Msg) := ⊤
  change Pr{let z ← (P) >>= (F)}[z.1 = none] = Pr{let z ← (P) >>= (G)}[z.1 = none] + _
  rw [prEvent_bind_eq_lintegral_of_discrete,prEvent_bind_eq_lintegral_of_discrete]
  unfold Credential.Session.average
  rw [← lintegral_add_left Measurable.of_discrete]
  exact lintegral_congr_ae (ae_of_all _ fun u => (C.pointwise p w h op τ.2 u).2.1)

theorem sampler_tv :
    tv Std D = Credential.Session.average P penalty := by
  have top := weighted P P F G penalty (fun u _ => (C.pointwise p w h op τ.2 u).1.le)
  rw [same,zero_add] at top
  refine le_antisymm top ?_
  let : MeasurableSpace (View L N k Msg) := ⊤
  have low := measure_absDiff_apply_le_measureETVDist Std D
    (s := {z | z.1 = none}) MeasurableSet.of_discrete
  rw [← prEvent_eq_evalDist_of_discrete Std (fun z => z.1 = none),
      ← prEvent_eq_evalDist_of_discrete D (fun z => z.1 = none),
      C.abort_extra p w h op τ] at low
  have fin : Pr{let z ← D}[z.1 = none] ≠ ⊤ := prEvent_ne_top _
  exact (ENNReal.add_le_add_iff_left fin).mp (ENNReal.absDiff_le_iff.mp low).1

end DeviceBinding.BbsDatePm.Config
