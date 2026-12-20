-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgePacket

/-! Only the signing reply controls whether to retain a nonce.
When the wallet rejects before reading, the charged decorations are erased
and the stored pre-attempt table is returned unchanged. The log is attached
on the scoring side. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open DeviceBinding.SharpDate.Profile (Rules)
open Profile.Lookups (State)
variable {Raw : Type} [DecidableEq Address]

def shown (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (prior : Honest.Table) (reply : Option Signature) (o : Replay.Decor) : Honest.Online.Visible :=
  match reply with
  | none => (none,none,prior)
  | some _ => (some n, decode p d n hash prior o)

abbrev InputTrace (Raw : Type) :=
  Registration Raw × Sample.Recorded.Plain Raw State Replay.Nonce32

def inspect (r : Rules) (z : InputTrace Raw) :
    (List FieldWord × Honest.Table) × Registration Raw × BLSScalarˣ × Honest.Trial Raw :=
  let v := z.2
  let k := v.2.1
  let p := z.1.parameters k
  let u := shown p (r.range p) (Replay.nonce32 v.2.2.2.1) r.hash v.1.2 v.1.1.2 v.2.2.2.2
  ((v.1.1.1,v.1.2),z.1,k,Honest.Online.attach (u,v.2.2.1))

theorem refusal (r : Rules) (R : Registration Raw) (k : BLSScalarˣ) (words : List FieldWord)
    (prior : Honest.Table) (n : Replay.Nonce32) (o : Replay.Decor) :
    inspect r (R,((words,none),prior),k,[],n,o) =
      ((words,prior),R,k,Honest.stopped prior) := rfl

theorem wallet_stop (r : Rules) (R : Registration Raw) (k : BLSScalarˣ)
    (words : List FieldWord) (prior : Honest.Table) (a : Entry Raw)
    (n : Replay.Nonce32) (dummy : Packet) (w : Replay.Words) :
    inspect r (R,((words,some a.reply),prior),k,[a],n,stop dummy,w) =
      ((words,prior),R,k,Honest.recorded a (Replay.nonce32 n) (none,prior)) := by
  simp [inspect, shown, stopped, Honest.Online.attach, Honest.recorded]

end DeviceBinding.SharpDate.Bridge
