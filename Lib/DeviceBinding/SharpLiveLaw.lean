-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpLiveBranchLaw

/-! No change in signing behavior, nonce or tape at the cost boundary.
The same ideal replay factor applies to every eligible release that
misses the prior. Occupied releases never contribute a returned pair. -/

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest OracleComp OracleSpec ENNReal

theorem scale_bind {A B : Type} (X : ProbComp A) (Y : A → ProbComp B)
    (event good : B → Prop) (ε : ℝ≥0∞)
    (eq : ∀ a, Pr{let z ← Y a}[event z] = Pr{let z ← Y a}[good z] * ε) :
    Pr{let z ← X >>= Y}[event z] = Pr{let z ← X >>= Y}[good z] * ε := by
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum,← ENNReal.tsum_mul_right]
  exact tsum_congr fun a => by rw [eq,mul_assoc]

open Honest.Online
variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)

variable [DecidableEq Address]
local notation "S" => scored p d hash cyclic x policy m pk h nonce start
local notation "M" => monitored p d hash cyclic x policy m pk h nonce start
local notation "Y" => Success p d hash x policy m pk
local notation "Hot" => Contact p d hash x start
local notation "E" => Matches p d hash x policy h
local notation "rate" => Replay.HonestRun.hitRate
variable (v : BLSScalar) (setup : Setup p x)
    (ok : Admissible p d policy m pk h v)
include setup ok

theorem exact_monitored :
    Pr{let z ← M}[Y z.1 ∧ E z] = Pr{let z ← M}[Y z.1 ∧ ¬ Hot z.1] * rate := by
  rw [monitored,prEvent_map,prEvent_map,scored]
  apply scale_bind
  intro e
  cases s : issue p x policy m pk e with
  | none => simp [Success,stopped]
  | some a =>
    obtain ⟨eq,ready⟩ := ready_of_issue p d x policy m pk h v setup ok e s
    have input : a.input = subject p (credential h a.input a.reply) := by
      rw [eq,ok.point]
      rfl
    apply scale_bind
    intro n
    apply scale_bind
    intro r
    exact exact_branch p d hash cyclic x policy m pk h start a n r
      (exact_entry p x policy m pk e s).2 input ready

theorem exact_online :
    let user := replayClient p policy d hash cyclic m pk h nonce start
    let game := challenge p x policy user
    Pr{let z ← game}[Y (attachReplay z).1 ∧ E (attachReplay z)] =
      Pr{let z ← game}[Y (attachReplay z).1 ∧ ¬ Hot (attachReplay z).1] * rate := by
  have bound := exact_monitored p d hash cyclic x policy m pk h nonce start v setup ok
  rw [← replay_law,prEvent_map,prEvent_map] at bound
  exact bound

end DeviceBinding.SharpDate.Keyed.Live
