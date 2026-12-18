-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeMonitor

/-! On an accepted original the monitor keeps the saved replay report,
including any actual siblings, and the original packet with the same
three replies. The framing tests therefore coincide on these trials. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type}
variable [DecidableEq Address]

private theorem payment_frame (p : Parameters) (d : Request) (hash : Digest)
    (prior : Honest.Table) (reply : Option Signature) (n : PluginNonce)
    (u : Replay.Saved × ℕ) (x : BLSScalar) (policy : Policy Raw) (log : Online.Log Raw)
    (yes : reply.isSome) (pass : Replay.Accepted p d n hash x u.1.1) :
    Keyed.Framed p d n hash x policy log u.1 ↔
      OnFrame p d hash x policy (attachReplay (payment p d hash prior reply n u,log)) := by
  obtain ⟨σ,rfl⟩ := Option.isSome_iff_exists.mp yes
  have act : live u.1.1.1 :=
    (Bool.and_eq_true_iff.mp ((Replay.decision p d n hash x u.1.1).mp pass).1).1
  have read := retain_decode p d n hash prior u.1.1 act
  rw [decode,ite_eq_left act] at read
  simp [OnFrame,attachReplay,payment,captureOf,act,Honest.save,readRecorded,read,pass]

variable (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt) (limit : Option ℕ)
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Exp" => Sample.Recorded.reference Draw Regs V
local notation "Whole" => Sample.Recorded.trials Draw Regs V 3 limit

theorem frame_miss_iff {z : ScoredTrace Raw} (hz : z ∈ support Whole) :
    Sample.FrameMiss z.1 V z.2.2 ↔
      Profile.Prefix.accepts r i (monitor r z) ∧
        ¬ Profile.framed (Profile.Prefix.scope r (monitor r z).1.2) i (monitor r z).2 := by
  have h : first z ∈ support Exp := by
    rw [← support_eq_of_evalDistEq (first_law R r i dummy path limit),support_map]
    exact ⟨z,hz,rfl⟩
  have pair := (paired R r i dummy path h).1
  rw [← accepts_strip,monitor_original,← pair]
  apply and_congr_right
  intro pass
  have yes := signed R r i dummy path h pass
  let k := z.2.2.1.1
  let p := z.1.parameters k
  exact not_congr (payment_frame p (r.range p) r.hash z.2.1.2 z.2.1.1.2
    (Replay.nonce32 z.2.2.1.2.2.1) (z.2.2.1.2.2.2,z.2.2.2) k
    (z.1.policy p) z.2.2.1.2.1 yes pass)

end DeviceBinding.SharpDate.Bridge
