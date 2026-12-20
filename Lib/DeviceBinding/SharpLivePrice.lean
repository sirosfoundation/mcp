-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpLiveBranch

/-! Initial signing and wallet failure, and replay miss on successes,
in the same trial. The latter is paid only on the probability mass of
successful presentation. No public verification is assumed. -/

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest OracleComp OracleSpec ENNReal
variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)

variable [DecidableEq Address] (ε : ℝ≥0∞)
local notation "S" => scored p d hash cyclic x policy m pk h nonce start
local notation "Pass" => Passes p d hash x policy m pk
local notation "Ret" => Returned p d hash x policy h
variable (v : BLSScalar) (setup : Setup p x)
    (ok : Admissible p d policy m pk h v)
include setup ok

theorem price (rate : PairPrice p d hash cyclic x start ε) :
    Pr{let z ← S}[Pass z ∧ ¬ Ret z] ≤ Pr{let z ← S}[Pass z] * ε := by
  unfold scored
  apply price_bind
  intro e
  cases s : issue p x policy m pk e with
  | none => simp [Passes, Success, stopped]
  | some a =>
    obtain ⟨eq,ready⟩ := ready_of_issue p d x policy m pk h v setup ok e s
    have input : a.input = subject p (credential h a.input a.reply) := by
      rw [eq,ok.point]
      rfl
    apply price_bind
    intro n
    apply price_bind
    intro r
    exact capture_price p d hash cyclic x policy m pk h start ε a n r rate
      (exact_entry p x policy m pk e s).2 input ready

theorem always (rate : PairPrice p d hash cyclic x start ε) :
    Pr{let z ← S}[Pass z] = (1 - Honest.fee)^3 ∧
    Pr{let z ← S}[Pass z ∧ ¬ Ret z] ≤ (1 - Honest.fee)^3 * ε ∧
    Pr{let z ← S}[¬ (Pass z ∧ Ret z)] ≤
      (1 - (1 - Honest.fee)^3) + (1 - Honest.fee)^3 * ε := by
  have yes : Pr{let z ← S}[Pass z] = (1 - Honest.fee)^3 :=
    scored_success p d hash cyclic x policy m pk h nonce start v setup ok
  have miss := price p d hash cyclic x policy m pk h nonce start ε v setup ok rate
  rw [yes] at miss
  refine ⟨yes,miss,?_⟩
  have or := prEvent_or_le S (fun z => ¬ Pass z) (fun z => Pass z ∧ ¬ Ret z)
  rw [prEvent_not_eq_one_sub,yes] at or
  refine (prEvent_mono _ _ _ ?_).trans (or.trans (add_le_add le_rfl miss))
  intro z no
  by_cases good : Pass z
  · exact .inr ⟨good,fun got => no ⟨good,got⟩⟩
  · exact .inl good

end DeviceBinding.SharpDate.Keyed.Live
