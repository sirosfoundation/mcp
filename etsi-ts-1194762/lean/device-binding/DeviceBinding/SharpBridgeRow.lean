-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeHit
import DeviceBinding.SharpBridgeBacked

/-! Every accepted original from this particular program has a supporting
issuance even if a subsequent replay has not found its siblings. -/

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

local notation "O" => Sample.Setup.reference Draw Regs V

theorem signed {z : InputTrace Raw} (hz : z ∈ support Exp)
    (pass : let k := z.2.2.1
            let p := z.1.parameters k
            Replay.Accepted p (r.range p) (Replay.nonce32 z.2.2.2.2.1) r.hash k z.2.2.2.2.2) :
    z.2.1.1.2.isSome := by
  have good := (paired R r i dummy path hz).1.mp pass
  obtain ⟨_,_,_,_,nonce,_⟩ := good
  cases h : z.2.1.1.2 with
  | none => simp [inspect, shown, h, Honest.Online.attach] at nonce
  | some _ => rfl

include ok

theorem has_row {z : InputTrace Raw} (hz : z ∈ support Exp) :
    ¬ Sample.NoRow z.1 V z.2.2 := by
  rintro ⟨pass,miss⟩
  have row := mapped_backed Draw Regs Read r i ok (in_wallet R r i dummy path ok hz)
  have visible := inspect_released r z (signed R r i dummy path hz pass) pass
  exact miss (row _ visible)

theorem no_row_zero :
    Pr{let z ← O}[Sample.NoRow z.1 V z.2] = 0 := by
  rw [← (Sample.Recorded.reference_law Draw Regs V).prEvent_eq,prEvent_map,prEvent_eq_zero_iff]
  exact fun _ hz => has_row R r i dummy path ok hz

end DeviceBinding.SharpDate.Bridge
