-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCapClient
import DeviceBinding.SharpReplayPriorCap

/-! Under coverage even a prior hit preserves the full observable
outcome of the honest one-call holder. Only the complete-run count
is clipped. The lemma compares the actual programs including both
stop branches and the sampled issuer's successful log. -/

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {Raw : Type} (p : Parameters) (x : BLSScalar) (policy : Policy Raw)
    (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (m : Raw) (pk : BlsG1) (h : BLSScalar) (nonce : ProbComp PluginNonce) (initial : Table)
    [DecidableEq Address]

theorem capture_clipped (n : PluginNonce) (w : Credential) (r : Draw d)
    (ready : Ready p d w x) :
    capCapture p d hash cyclic initial n w r =ᵈ
      (fun z => (z.1,z.2.1,min z.2.2 4)) <$> capture p d n hash cyclic w r initial := by
  rw [capCapture,capture]
  by_cases go : keep p w r.t r.rho = true
  · rw [ite_eq_left go,ite_eq_left go,Functor.map_map]
    have law := (Replay.HonestRun.prior_clipped p d n hash cyclic w r initial x
      (eligible p d w x r ready go)).map (save p d n hash initial)
    rw [Functor.map_map] at law
    exact law
  · rw [ite_eq_right go,ite_eq_right go,map_pure]
    exact EvalDistEq.rfl

end DeviceBinding.SharpDate.Honest.Online
