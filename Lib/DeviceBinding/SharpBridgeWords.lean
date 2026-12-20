-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeReprice
import DeviceBinding.SharpReplayFullJoint

/-! Resample the actual number of complete executions for a committed draw.
The wallet and all of its replays still use one draw. The same projection
works before and after the operational cutoff. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


def wordsAt (limit : Option ℕ) : WordPrice :=
  match limit with
  | none => Replay.HonestRun.fullCost
  | some t => fun old ex => min (Replay.HonestRun.fullCost old ex) (t+1)

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    [DecidableEq Address] (prior : Honest.Table)
local notation "O" => Replay.original p d n hash prior
variable (limit : Option ℕ)

variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (dummy : Packet) (x : BLSScalar)
local notation "F" => fixed p d n hash cyclic w dummy
local notation "P" => random p d n hash cyclic w dummy
local notation "Exe" => execute p d n hash prior limit
local notation "Test" => Repriced p d n hash prior limit (wordsAt limit)

theorem fixed_repriced (ready : Honest.Ready p d w x) (rnd : Honest.Draw d) : Test (F rnd) := by
  unfold fixed
  split
  · rename_i keep
    have ok := Honest.eligible p d w x rnd ready keep
    apply reprice_live p d n hash prior limit (wordsAt limit) cyclic w rnd x ok
    cases limit with
    | none => exact Replay.HonestRun.full_joint p d n hash cyclic w rnd prior x ok
    | some t => exact Replay.HonestRun.joint_at p d n hash cyclic w rnd prior x ok t
  · exact reprice_stop p d n hash prior limit (wordsAt limit) dummy

theorem frozen_exec :
    Exe P =ᵈ (Honest.draws d >>= fun t => Exe (F t)) := by
  have E := random_replay p d n hash prior cyclic w dummy
  cases limit with
  | none => exact E
  | some t =>
    refine (Replay.capped_law p d n hash prior P 3 t).trans ?_
    refine (E.map _).trans ?_
    rw [map_bind]
    apply EvalDistEq.bind_right
    intro rnd
    exact (Replay.capped_law p d n hash prior (F rnd) 3 t).symm

theorem random_repriced (ready : Honest.Ready p d w x) : Test P := by
  refine ((frozen_exec p d n hash prior limit cyclic w dummy).map
    (fun z => (z.1.1,z.2))).trans ?_
  rw [map_bind,random,sample_original,bind_assoc]
  apply EvalDistEq.bind_right
  exact fixed_repriced p d n hash prior limit cyclic w dummy x ready

end DeviceBinding.SharpDate.Bridge
