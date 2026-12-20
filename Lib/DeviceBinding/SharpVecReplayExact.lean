-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecAnswers
import DeviceBinding.SharpVecReplayOrigin

/-! Any actual returned triple on an eligible honest draw gives the
very credential, vector and opening coins used by the wallet. -/

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
variable {L N D : ℕ}
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Honest.Draw p) [DecidableEq (Address L N D)] (σ : Table L N D)

local notation "A" => respond p n hash cyclic w r
local notation "P" => threeCalls p n hash cyclic w r

theorem exact_report (x : BLSScalar)
    (ready : Honest.Ready p w x) (go : Honest.keep p w r.t r.rho = true)
    {z} (hz : z ∈ support (cappedTrial p n hash σ P 3 3)) {s} (got : z.1.2 = some s) :
    Accepted p n hash x z.1.1 ∧ Native p n hash z.1.1.1 s ∧
    Keyed.Valid p n hash z.1.1.1 s x w r.rho ∧
    Keyed.report p n hash z.1.1.1 s = .credential w r.rho := by
  have fullRun := capped_return p n hash cyclic w r σ hz got
  obtain ⟨pairs,a,b,orig,hh,hv,hd,_⟩ := same_tape p n hash cyclic w r σ fullRun got
  exact ⟨three_pass p n hash cyclic w r σ x ready go z fullRun,pairs,
    Honest.exact_answers p n hash cyclic w r x ready go _ _ a b
      (congrArg Prod.fst orig) hh hv hd pairs⟩

end DeviceBinding.SharpVec.Replay
