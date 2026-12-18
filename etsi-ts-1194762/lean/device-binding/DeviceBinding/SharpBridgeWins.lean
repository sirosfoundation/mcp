-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeCharged

/-! The monitor preserves the challenger-side report together with
its issuer and successful log. A refusal or an inactive packet induces
no submitted report, even though its scored counter is one. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Honest.Online Privacy.Sampled Keyed OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {Raw H : Type}

def monitorAnswer (r : Profile.Rules) (u : Profile.Prefix.Trial H Raw) : Sample.Answer Raw :=
  let k := u.2.2.1
  let p := u.2.1.parameters k
  let a := attachReplay u.2.2.2
  (k,Live.answerOf p (r.range p) r.hash a.1.nonce a.2.1,a.1.log)

variable [DecidableEq Address] (R : Registration Raw) (r : Profile.Rules)
    (i : Inputs Raw) (dummy : Packet) (path : Profile.Lookups.ListAt) (limit : Option ℕ)
local notation "V" => strategy R r i dummy path
local notation "Whole" => Sample.Recorded.trials (pure ()) (fun _ : Unit => R) V 3 limit

theorem send_monitor {z : ScoredTrace Raw} (hz : z ∈ support Whole) :
    Sample.send z.1 V z.2.2 = monitorAnswer r (monitor r z) := by
  let k := z.2.2.1.1
  let p := z.1.parameters k
  let d := r.range p
  let n := Replay.nonce32 z.2.2.1.2.2.1
  let log := z.2.2.1.2.1
  let saved := z.2.2.1.2.2.2
  let paid := payment p d r.hash z.2.1.2 z.2.1.1.2 n (saved,z.2.2.2)
  change (k,submit p d n r.hash saved,log) =
    (k,Live.answerOf p d r.hash paid.1 paid.2.2.1,log)
  unfold paid
  cases h : z.2.1.1.2 with
  | none =>
    have absent : saved.2 = none := (refusal_charge R r i dummy path limit hz h).2.1
    simp [payment,Live.answerOf,submit,absent]
  | some σ =>
    by_cases on : live saved.1.1
    · simp [payment,captureOf,on,Honest.save,Live.answerOf]
    · have absent : saved.2 = none := (inactive_charge R r i dummy path limit hz on).2.1
      simp [payment,captureOf,on,Live.answerOf,submit,absent]

theorem monitor_test {z : ScoredTrace Raw} (hz : z ∈ support Whole)
    {Y : Type} (f : Registration Raw → Sample.Answer Raw → Y) :
    f z.1 (Sample.send z.1 V z.2.2) =
      f (monitor r z).2.1 (monitorAnswer r (monitor r z)) := by
  rw [send_monitor R r i dummy path limit hz]
  rfl

theorem won_iff {z : ScoredTrace Raw} (hz : z ∈ support Whole) :
    Sample.won z.1 (Sample.send z.1 V z.2.2) ↔
      Profile.reportsWin (Profile.Prefix.scope r (monitor r z).1.2) i (monitor r z).2 := by
  rw [send_monitor R r i dummy path limit hz]
  exact Iff.rfl

end DeviceBinding.SharpDate.Bridge
