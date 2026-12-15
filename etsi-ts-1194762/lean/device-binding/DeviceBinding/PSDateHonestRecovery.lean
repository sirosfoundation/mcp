-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.PSDateOriginal

/-! # The registered recovery event on an actual honest issuance

The joint event reduces to a plain miss here because the original law
gives acceptance and the exact singleton log with probability one.
This does not set the advantages of any of the reductions to zero. -/

namespace DeviceBinding.PSDate.Config
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT Nonce : Type} (C : Config L N D Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (M : Fin L → Msg) (pack : Nonce → PluginNonce)
    (digest : BindingDigest) (tape : C.Tape)

local notation "H" => Address GT L N D
local notation "Out" => BbsDate.Decorated (Packet L N D Msg)
local notation "X" => C.pair e
local notation "J" => C.signer e base


local notation "A" => C.issueAndPresent e cyclic M pack digest tape
variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]
    (adm : C.admits M)
    (lo : C.date.lo ≤ (C.encode (M (C.pos C.date.position))).val)
    (hi : (C.encode (M (C.pos C.date.position))).val ≤ C.date.hi)


open ENNReal
local notation "enc" => (fun n => Subtype.val (pack n))
variable [Fintype Nonce] [Inhabited Msg] [DecidableEq Msg]
    (inj : Function.Injective (fun n => (pack n).val))
include adm lo hi inj

theorem honestRecovery :
    Pr{let z ← (X).onlineRetained J A 2}[¬ C.Recovered e enc z.1 ∨ z.1.1.2.1 ≠ [M]] ≤
      (4 * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord + (X).onlineScans J A 2 ∧
    expRuns ((X).onlineRetained J A 2) ≤ 5 := by
  obtain ⟨s,h₁,h₂⟩ := C.callBounds e cyclic M pack digest tape
  obtain ⟨law,fail,cost⟩ := C.recovery e base enc A 0 2 1 s inj h₁ h₂
  have one := C.honestAccepts e base cyclic M pack digest tape adm lo hi
  rw [← law.prEvent_eq,prEvent_map] at one
  refine ⟨(prEvent_mono_of_support _ _ _ ?_).trans (fail.trans (le_of_eq ?_)),?_⟩
  · intro z hz h
    obtain ⟨accepted,log⟩ := (prEvent_eq_one_iff _ _).mp one z hz
    exact ⟨accepted,h.resolve_right (not_not.mpr log)⟩
  · norm_num
  · norm_num at cost
    exact cost

theorem honestStopped (n : ℕ) :
    Pr{let z ← (X).onlineCapped J A 2 n}[¬ C.Recovered e enc z.1 ∨ z.1.1.2.1 ≠ [M]] ≤
      (4 * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
        ((X).onlineLimitedScans J A 2 (n+1) + 5 / ((n+1 : ℕ) : ℝ≥0∞)) ∧
    (∀ z ∈ support ((X).onlineCapped J A 2 n), z.2 ≤ n+1) := by
  obtain ⟨s,h₁,h₂⟩ := C.callBounds e cyclic M pack digest tape
  obtain ⟨law,fail,cost⟩ := C.capped e base enc A 0 2 1 n s inj h₁ h₂
  have one := C.honestAccepts e base cyclic M pack digest tape adm lo hi
  rw [← law.prEvent_eq,prEvent_map] at one
  refine ⟨(prEvent_mono_of_support _ _ _ ?_).trans (fail.trans (le_of_eq ?_)),cost⟩
  · intro z hz h
    obtain ⟨accepted,log⟩ := (prEvent_eq_one_iff _ _).mp one z hz
    exact ⟨accepted,h.resolve_right (not_not.mpr log)⟩
  · norm_num

end DeviceBinding.PSDate.Config
