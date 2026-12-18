-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpLiveDecomposition
import DeviceBinding.SharpLiveView
import DeviceBinding.SharpReplayRational

/-! One price for the prior. It is the exact distance to this particular
suppressing simulator, and the mass to remove from honest acceptance
before applying the exact scalar replay factor. All probabilities use
unfiltered online trials, including signing refusals and wallet stops. -/

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest OracleComp OracleSpec ENNReal
open Honest.Online Privacy Privacy.Sampled
variable {Raw : Type} (s : Scope) (R : Registration Raw) (i j : Inputs Raw)

open Session
variable [DecidableEq Address]
local notation "I" => plan s i
local notation "T" => R.sampled (R.replayHolder I)
local notation "Y" => AcceptedRun R I
local notation "G" => ReturnedRun R I
local notation "H" => Touched R I
local notation "D" => tv (real s R i) (simulated s R)
local notation "a" => (1 - Honest.fee)^3
local notation "π" => Replay.HonestRun.hitRate

variable (cov : ∀ p, R.Installed p → good s R i p)
include cov

theorem contact_tv : D = Pr{let z ← T}[H z] := by
  let test (z : BLSScalarˣ × Honest.Trial Raw) :=
    Privacy.Exact.detected s (fromTrial s R z.1 z.2)
  have project := (R.sampled_replay_original I).prEvent_eq test
  rw [prEvent_map,prEvent_map] at project
  exact (Privacy.Exact.exact_sampled s R i cov).trans project.symm

theorem recovered_mass :
    Pr{let z ← T}[Y z ∧ G z] = (a - D) * π := by
  rw [sampled_recovery R I cov,contact_tv s R i cov]

theorem from_empty (empty : ∀ p, R.Installed p → s.prior p = fun _ => none) :
    Pr{let z ← T}[Y z ∧ G z] = a * Replay.HonestRun.onePass^3 ∧
    completeRuns T (fun z => counter z.2) = 4 * a ∧
    observation s R i =ᵈ keySimulated s R := by
  have zero : D = 0 := le_bot_iff.mp
    ((sampled_privacy s R i 0 fun p hp => ⟨cov p hp,empty_limit s p (empty p hp)⟩).trans
      rate_zero.le)
  refine ⟨?_,R.sampled_four_exact I cov empty,observe_empty s R i cov empty⟩
  rw [recovered_mass s R i cov,zero,tsub_zero,Replay.HonestRun.cube]

theorem covered_prior (m : ℕ) (cap : ∀ p, R.Installed p → limited s m p) :
    D ≤ rate m ∧
    (a - rate m) * π ≤ Pr{let z ← T}[Y z ∧ G z] ∧
    completeRuns T (fun z => counter z.2) ≤ 10 * a := by
  have upper := sampled_privacy s R i m (fun p hp => ⟨cov p hp,cap p hp⟩)
  refine ⟨upper,?_,R.sampled_honest_cost I cov⟩
  rw [recovered_mass s R i cov]
  exact mul_le_mul_left (tsub_le_tsub_left upper _) _

end DeviceBinding.SharpDate.Keyed.Live
