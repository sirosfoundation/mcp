-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpHonestTimeoutExact

/-! Price a supplied one-show timeout law at the actual public inputs.
A signing refusal consumes no nonce or simulator draw. Its complementary
mass is constant in the issuer key and factors out of the expectation
over the actual keys and their supported nonces. -/

namespace DeviceBinding.SharpDate.Privacy.Timeout
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec
open ENNReal Session Sampled
open Honest (Table Ready)
open Honest.Online (Registration)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192


open MeasureTheory

abbrev Price := Parameters → PluginNonce → ℝ≥0∞

variable {Raw : Type} (s : Scope) (R : Registration Raw)
    (i : Inputs Raw) (K : Kernel) (t : ℕ) (cost : Price)

noncomputable def fee : ℝ≥0∞ :=
  (1 - Honest.fee) * average Honest.Online.keys (fun k =>
    let p := R.parameters k
    average (s.nonce p) (cost p))

def RateAt (k : BLSScalarˣ) : Prop :=
  let p := R.parameters k
  ∀ n ∈ support (s.nonce p),
    Pr{let z ← K t p (s.range p) n s.hash R.cyclic (s.prior p)}[z = none] = cost p n

theorem draw_price (k : BLSScalarˣ) (rates : RateAt s R K t cost k) (e : BLSScalar) :
    let p := R.parameters k
    Pr{let z ← onDraw s K t p R.cyclic e}[z = none] =
      if (k : BLSScalar) + e = 0 then 0 else average (s.nonce p) (cost p) := by
  let : MeasurableSpace PluginNonce := ⊤
  dsimp only
  unfold onDraw
  simp only [Coin.public_test (R.parameters k) k (R.setup k) e]
  split
  · simp
  · rw [prEvent_bind_eq_lintegral_of_discrete]
    apply lintegral_congr_ae
    apply ae_evalDist_of_forall_mem_support
    intro n hn
    dsimp only
    rw [prEvent_map]
    simpa only [Option.map_eq_none_iff] using rates n hn

theorem key_price (k : BLSScalarˣ) (rates : RateAt s R K t cost k) :
    let p := R.parameters k
    Pr{let z ← atIssuer s K t p R.cyclic}[z.2 = none] =
      (1 - Honest.fee) * average (s.nonce p) (cost p) := by
  dsimp only
  unfold atIssuer
  rw [← Honest.cancellation (k : BLSScalar),← prEvent_not_eq_one_sub,
    prEvent_bind_eq_tsum,prEvent_eq_tsum_ite ($ᵗ BLSScalar)
      (fun e => ¬(k : BLSScalar) + e = 0),← ENNReal.tsum_mul_right]
  refine tsum_congr fun e => ?_
  rw [prEvent_map,prEvent_map]
  simp only [Option.map_eq_none_iff]
  rw [draw_price s R K t cost k rates e]
  by_cases h : (k : BLSScalar) + e = 0
  · rw [ite_eq_left h,ite_eq_right (not_not.mpr h),mul_zero,zero_mul]
  · rw [ite_eq_right h,ite_eq_left h]

theorem retained_price (rates : ∀ k, RateAt s R K t cost k) :
    Pr{let z ← retained s R K t}[z.2.2 = none] = fee s R cost := by
  let : MeasurableSpace BLSScalarˣ := ⊤
  rw [retained,prEvent_bind_eq_lintegral_of_discrete,fee]
  unfold Session.average
  rw [← lintegral_const_mul _ Measurable.of_discrete]
  apply lintegral_congr_ae
  apply ae_evalDist_of_forall_mem_support
  intro k _
  dsimp only
  rw [prEvent_map]
  exact key_price s R K t cost k (rates k)

theorem simulated_price (rates : ∀ k, RateAt s R K t cost k) :
    Pr{let z ← simulate s R K t}[z = none] = fee s R cost := by
  rw [finish_mass,retained_price s R K t cost rates]

variable [DecidableEq Address]

theorem joint_price (ok : ∀ p, R.Installed p → good s R i p)
    (close : ∀ k, LocalAt s R K t k) (rates : ∀ k, RateAt s R K t cost k) :
    tv (includeReal <$> coinReal s R i) (retained s R K t) = fee s R cost :=
  (exact_joint s R i K t ok close).trans (retained_price s R K t cost rates)

theorem priced (ok : ∀ p, R.Installed p → good s R i p)
    (close : ∀ k, LocalAt s R K t k) (rates : ∀ k, RateAt s R K t cost k) :
    tv (some <$> coinReal s R i) (simulate s R K t) = fee s R cost :=
  (exact_sampled s R i K t ok close).trans (simulated_price s R K t cost rates)

end DeviceBinding.SharpDate.Privacy.Timeout
