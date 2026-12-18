-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacyCost

/-! Average over one public preparation before any retries. An empty
set of possible earlier replies needs just one trial and cannot time
out if that trial is allowed. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 440000
set_option maxRecDepth 8192
open ENNReal Session

namespace Supplied
open MeasureTheory

variable {A : Type} (draw : ProbComp A) (hit : A → Prop)
    (cost : A → ℝ≥0∞) (base extra : ℝ≥0∞)

theorem sparse (ordinary : ∀ a, ¬hit a → cost a ≤ base)
    (exception : ∀ a, hit a → cost a ≤ base + extra) :
    average draw cost ≤ base + extra * Pr{let a ← draw}[hit a] := by
  let : MeasurableSpace A := ⊤
  let S := {a | hit a}
  have meas : MeasurableSet S := trivial
  have cmp : cost ≤ (fun a : A => base + S.indicator (fun _ => extra) a) := by
    intro a
    by_cases h : a ∈ S
    · simpa only [Set.indicator_of_mem h] using exception a h
    · simpa only [Set.indicator_of_notMem h,add_zero] using ordinary a h
  unfold Session.average
  refine le_trans (lintegral_mono cmp) ?_
  rw [lintegral_add_left measurable_const,lintegral_indicator meas,
    setLIntegral_const,lintegral_const,prEvent_eq_evalDist_of_discrete]
  exact add_le_add (mul_le_of_le_one_right' (evalDist_apply_univ_le_one draw)) le_rfl

noncomputable def work (m : ℕ) : ℝ≥0∞ := ((m+1 : ℕ) : ℝ≥0∞)^3

theorem work_mono {l m : ℕ} (size : l ≤ m) : work l ≤ work m := by
  apply pow_le_pow_left'
  exact Nat.cast_le.mpr (Nat.add_le_add_right size 1)

variable (cards : A → ℕ) (m : ℕ)

theorem average_work (height : ∀ a, cards a ≤ m) (cold : ∀ a, ¬hit a → cards a = 0) :
    average draw (fun a => work (cards a)) ≤
      1 + (work m - 1) * Pr{let a ← draw}[hit a] := by
  apply sparse
  · intro a h
    simp [work,cold a h]
  · intro a _
    exact (work_mono (height a)).trans le_add_tsub

theorem average_timeout (height : ∀ a, cards a ≤ m) (cold : ∀ a, ¬hit a → cards a = 0)
    (t : ℕ) :
    average draw (fun a => timeoutFee (cards a) (t+1)) ≤
      timeoutFee m (t+1) * Pr{let a ← draw}[hit a] := by
  refine le_trans (sparse draw hit _ 0 (timeoutFee m (t+1)) ?_ ?_) (by simp)
  · intro a h
    simp [timeoutFee,cold a h]
  · intro a _
    rw [zero_add]
    exact timeout_mono (height a) _

end Supplied
end DeviceBinding.SharpDate.Privacy
