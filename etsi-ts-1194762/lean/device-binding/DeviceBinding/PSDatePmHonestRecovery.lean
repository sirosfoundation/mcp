-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmDirectLive

/-! # Apply retained recovery to a real single-call PS applicant

A tape whose mask passes always verifies. The direct sampler passes
on its entire support. Here the bounds still refer to the recovery
algorithm, whose failure is separate from honest verification. -/

namespace DeviceBinding.PSDatePm.Config
open PSDate (Holder)
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {Msg GT Nonce : Type} (C : Config L N D k Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (M : Fin L → Msg) (pack : Nonce → PluginNonce)
    (digest : BindingDigest) (tape : C.Tape)

local notation "H" => Address GT L N D
local notation "Out" => Family.Decorated 2 (Packet L N D k Msg)
local notation "X" => C.pair e
local notation "J" => C.toConfig.signer e base


local notation "A" => C.issueAndPresent e cyclic M pack digest tape
variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]
    (ok : C.Ready M) (kept : C.keep tape.mask = true)

open ENNReal

local notation "enc" => (fun n => Subtype.val (pack n))
variable [Fintype Nonce] [Inhabited Msg] [DecidableEq Msg]
    (inj : Function.Injective (fun n => (pack n).val))
include ok kept inj

theorem honestRecovery :
    Pr{let z ← (X).onlineRetained J A 3}[¬ C.Recovered e enc z.1 ∨ z.1.1.2.1 ≠ [M]] ≤
      (6 * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord + (X).onlineScans J A 3 ∧
    expRuns ((X).onlineRetained J A 3) ≤ 7 := by
  obtain ⟨s,h₁,h₂⟩ := C.callBounds e cyclic M pack digest tape
  obtain ⟨law,fail,cost⟩ := C.recovery e base enc A 0 3 1 s inj h₁ h₂
  have one := C.honestAccepts e base cyclic M pack digest tape ok kept
  rw [← law.prEvent_eq,prEvent_map] at one
  refine ⟨(prEvent_mono_of_support _ _ _ ?_).trans (fail.trans (le_of_eq ?_)),?_⟩
  · intro z hz h
    obtain ⟨accepted,log⟩ := (prEvent_eq_one_iff _ _).mp one z hz
    exact ⟨accepted,h.resolve_right (not_not.mpr log)⟩
  · norm_num
  · norm_num at cost
    exact cost

theorem honestStopped (n : ℕ) :
    Pr{let z ← (X).onlineCapped J A 3 n}[¬ C.Recovered e enc z.1 ∨ z.1.1.2.1 ≠ [M]] ≤
      (6 * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
        ((X).onlineLimitedScans J A 3 (n+1) + 7 / ((n+1 : ℕ) : ℝ≥0∞)) ∧
    (∀ z ∈ support ((X).onlineCapped J A 3 n), z.2 ≤ n+1) := by
  obtain ⟨s,h₁,h₂⟩ := C.callBounds e cyclic M pack digest tape
  obtain ⟨law,fail,cost⟩ := C.capped e base enc A 0 3 1 n s inj h₁ h₂
  have one := C.honestAccepts e base cyclic M pack digest tape ok kept
  rw [← law.prEvent_eq,prEvent_map] at one
  refine ⟨(prEvent_mono_of_support _ _ _ ?_).trans (fail.trans (le_of_eq ?_)),cost⟩
  · intro z hz h
    obtain ⟨accepted,log⟩ := (prEvent_eq_one_iff _ _).mp one z hz
    exact ⟨accepted,h.resolve_right (not_not.mpr log)⟩
  · norm_num

end DeviceBinding.PSDatePm.Config
