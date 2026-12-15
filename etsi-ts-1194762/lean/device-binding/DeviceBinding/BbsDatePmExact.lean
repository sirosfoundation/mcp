-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmComparison

/-! # Closed form for the exact BBS triple mask loss

Earlier identity and sampling aborts appear identically on the two
sides. Only an actually returned BBS and DATE output exposes a new
failure with probability one over the field order. -/

namespace DeviceBinding.BbsDatePm.Config
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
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

theorem fee :
    Credential.Session.average (C.prefixRun p w τ.1) penalty =
      Pr{let z ← p.wallet w τ.1}[z.1 ≠ none] / blsOrder := by
  classical
  let : MeasurableSpace (Coins N × Result L N Msg) := ⊤
  let b : Set (Coins N × Result L N Msg) := {u | u.2.1 ≠ none}
  have eq : (penalty : (Coins N × Result L N Msg) → ℝ≥0∞) =
      b.indicator (fun _ => (blsOrder : ℝ≥0∞)⁻¹) := by
    funext u
    by_cases q : u.2.1 = none <;> simp [b,penalty,Set.indicator,q]
  rw [← C.forget p w,prEvent_map,prEvent_eq_evalDist_of_discrete,
    Credential.Session.average,eq,lintegral_indicator MeasurableSet.of_discrete,
    setLIntegral_const,div_eq_mul_inv,mul_comm]

include op h
theorem exact_difference :
    tv (C.attempt p w ($ᵗ Mask) τ) (C.attempt p w (C.directMasks h) τ) =
      Pr{let z ← p.wallet w τ.1}[z.1 ≠ none] / blsOrder :=
  (C.sampler_tv p w h op τ).trans (C.fee p w τ)

theorem exact_abort :
    Pr{let z ← C.attempt p w ($ᵗ Mask) τ}[z.1 = none] =
      Pr{let z ← p.wallet w τ.1}[z.1 = none] +
      Pr{let z ← p.wallet w τ.1}[z.1 ≠ none] / blsOrder := by
  rw [C.abort_extra p w h op τ,C.direct_abort p w _ op τ,C.fee p w τ]

end DeviceBinding.BbsDatePm.Config
