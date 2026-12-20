-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeTallyStep
import DeviceBinding.SharpReplayFreshBit

/-! Joint public law on one fixed eligible wallet draw, including
the original verifier words, charged count and sibling-return bit. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Replay.HonestRun

set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d) [DecidableEq Address] (prior : Honest.Table)
local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "P" => Replay.threeCalls p d n hash cyclic w r

theorem eligible_tally (x : BLSScalar) (ready : Eligible p d w r.t r.rho x)
    (limit : Option ℕ) :
    (fun z => (z.1.1,z.2,z.1.2.isSome)) <$> execute p d n hash prior limit P =ᵈ
      (Replay.original p d n hash prior P >>= tallyAt limit (prior ∘ Q)) := by
  by_cases on : (∀ i, prior (Q i) = none) ∧ 3 ≤ limit.getD 3
  · have eq := sufficient_limit p d n hash cyclic w r prior x ready limit on.1 on.2
    refine (eq.map _).trans ?_
    refine (fresh_joint p d n hash cyclic w r prior x ready on.1).trans ?_
    exact EvalDistEq.bind_right _ fun o => (tally_fresh limit (prior ∘ Q) on.1 on.2 o).symm
  · exact blocked_tally p d n hash cyclic w r prior x ready limit on

end DeviceBinding.SharpDate.Bridge
