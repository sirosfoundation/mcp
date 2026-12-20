-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeActive

/-! The four-execution experiment, projected to the actual live monitoring
record. The nonce hidden at refusal and the marker-only work are internal
to the scored experiment. All retained siblings come from the same trial. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt)

variable [DecidableEq Address]
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Read" => Profile.Lookups.read path
local notation "Runs" => Profile.AfterKey.runs Draw Regs Read r i
local notation "Exp" => Sample.Recorded.reference Draw Regs V
local notation "Init" => Profile.Prefix.scope r (fun _ => none)

local notation "Hit" => Sample.Recorded.hits Draw Regs V
variable (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)

local notation "Active" => Sample.Recorded.trials Draw Regs V 3 (some 3)
local notation "ReplayAll" => Sample.Setup.trial Draw Regs V 3 (some 3)

theorem four_law :
    monitor r <$> Active =ᵈ Runs := by
  simp only [Profile.AfterKey.runs, Profile.AfterKey.after, Sample.Recorded.trials,
    Sample.Setup.joint, Sample.Recorded.full, pure_bind, map_bind, Functor.map_map]
  apply EvalDistEq.bind_right
  intro key
  let P := R.parameters key
  have startEq := Honest.Online.ReadList.start_law path (Profile.Lookups.request i)
      P (key : BLSScalar) (R.policy P)
  change start P key (R.policy P) (V).client = _ at startEq
  rw [Sample.Recorded.playAt,startEq,bind_assoc,map_bind]
  apply EvalDistEq.bind_right
  rintro ⟨answers,σ⟩
  have E := play_key R r i dummy key answers σ
  simp only [playPost,map_bind,Functor.map_map] at E
  simp only [bind_assoc, pure_bind, map_bind,Functor.map_map]
  exact E

theorem on_path {z : ScoredTrace Raw} (hz : z ∈ support Active) :
    monitor r z ∈ support Runs := by
  rw [← support_eq_of_evalDistEq (four_law R r i dummy path),support_map]
  exact ⟨z,hz,rfl⟩

end DeviceBinding.SharpDate.Bridge
