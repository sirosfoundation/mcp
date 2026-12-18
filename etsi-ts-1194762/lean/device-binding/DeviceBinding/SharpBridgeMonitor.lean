-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeTrial
import DeviceBinding.SharpBridgeCapCapture

/-! Project the scored execution to the honest monitoring record. The original
wallet only records executions from a signed and released packet. The
charged count of the scored program remains in the source. -/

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

def payment (p : Parameters) (d : Request) (hash : Digest) (prior : Honest.Table)
    (reply : Option Signature) (n : PluginNonce) (u : Replay.Saved × ℕ) : ReplayOutput :=
  match reply with
  | none => (none,(none,prior),none,0)
  | some _ => (some n,captureOf p d n hash prior u)

def monitor (r : Profile.Rules) (z : ScoredTrace Raw) : Profile.Prefix.Trial (List FieldWord) Raw :=
  let v := z.2
  let k := v.2.1.1
  let p := z.1.parameters k
  let tag := v.2.1.2.2.1
  let u := (v.2.1.2.2.2,v.2.2)
  let a := payment p (r.range p) r.hash v.1.2 v.1.1.2 (Replay.nonce32 tag) u
  ((v.1.1.1,v.1.2),z.1,k,a,v.2.1.2.1)

theorem monitor_original (r : Profile.Rules) (z : ScoredTrace Raw) :
    strip (monitor r z) = inspect r (first z) := by
  rcases z with ⟨R,⟨⟨ws,reply⟩,prior⟩,⟨k,log,tag,saved⟩,runs⟩
  cases reply with
  | none => rfl
  | some σ =>
    by_cases h : live saved.1.1
    · simp [strip,monitor,payment,captureOf,first,inspect,shown,decode,h,
        Sample.forget,Sample.remove,Replay.project,attachReplay,Honest.save,Honest.Online.attach]
    · simp [strip,monitor,payment,captureOf,first,inspect,shown,decode,h,
        Sample.forget,Sample.remove,Replay.project,attachReplay,Honest.Online.attach]

theorem monitor_log (r : Profile.Rules) (z : ScoredTrace Raw) :
    (monitor r z).2.2.2.2 = z.2.2.1.2.1 := rfl

end DeviceBinding.SharpDate.Bridge
