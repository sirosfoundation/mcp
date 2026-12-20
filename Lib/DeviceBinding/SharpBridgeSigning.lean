-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCapSampled

/-! Expand the single signing call, without an admission condition.
The holder sees the optional reply. Only the challenger attaches the
successful log, which is empty if the draw or request is refused. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Honest Honest.Online OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem capped_signing {Raw : Type} [DecidableEq Address] (R : Registration Raw)
    (plan : Plan Raw) (k : BLSScalarˣ) :
    let q := R.parameters k
    challenge q k (R.policy q) (R.cappedHolder plan) = (do
      let e ← $ᵗ BLSScalar
      let a := issue q k (R.policy q) (plan.raw q) (plan.point q) e
      (fun o => (o,a.toList)) <$> capAnswer q (R.policy q) (plan.range q) plan.hash
        R.cyclic (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q)
        (plan.prior q) (a.map Entry.reply) (fun _ => none)) := by
  let q := R.parameters k
  dsimp only
  rw [Replay.challenge_at q k (R.policy q) (R.cappedHolder plan)
        (report (oneRequest (plan.raw q) (plan.point q))
          (capAnswer q (R.policy q) (plan.range q) plan.hash R.cyclic
            (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q))) rfl,
      report_law]
  simp only [start,attempts,oneRequest,simulateQ_spec_query,phase,StateT.run,
    publicStep,bind_assoc,pure_bind,map_bind,map_pure]
  refine bind_congr fun e => ?_
  cases hs : issue q k (R.policy q) (plan.raw q) (plan.point q) e <;>
    simp [reply,successful,entry,hs] <;> rfl

end DeviceBinding.SharpDate.Bridge
