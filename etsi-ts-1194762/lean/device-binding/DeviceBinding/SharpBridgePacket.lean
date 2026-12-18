-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrefixCharge

/-! The mandatory packet interface uses a rejected point only on the absent
branch. Its scored cache is projected back to the actual wallet cache. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


def stop (dummy : Packet) : Packet :=
  { dummy with points := { dummy.points with blinded := 0 } }

def live (o : Packet) : Bool := decide (o.points.blinded ≠ 0 ∧ o.points.commitment ≠ 0)

@[simp] theorem stop_live (dummy : Packet) : live (stop dummy) = false := by
  simp [live, stop]

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (dummy : Packet)

def fixed (rnd : Honest.Draw d) : Replay.Prover :=
  if Honest.keep p w rnd.t rnd.rho then Replay.threeCalls p d n hash cyclic w rnd
  else pure (stop dummy)

variable [DecidableEq Address] (prior : Honest.Table)

def decode (o : Replay.Decor) : Honest.Result :=
  if live o.1 then Honest.restore p d n hash prior o else (none,prior)

theorem stopped (words : Replay.Words) :
    decode p d n hash prior (stop dummy,words) = (none,prior) := by
  simp [decode]

end DeviceBinding.SharpDate.Bridge
