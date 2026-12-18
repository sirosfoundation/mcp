-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeVisible

/-! Forgetting the recorded pre-nonce state preserves the trial counter
used by Setup.executions. This is separate from the four scored
reduction advantages and the budget for issuer calls. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Honest.Online Privacy.Sampled Keyed ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {Raw : Type} [DecidableEq Address] (R : Registration Raw) (r : Profile.Rules)
    (i : Inputs Raw) (dummy : Packet) (path : Profile.Lookups.ListAt) (limit : Option ℕ)
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path

theorem trial_metric :
    expRuns (Prod.snd <$> Sample.Setup.trial Draw Regs V 3 limit) =
      expRuns (counted r <$> Sample.Recorded.trials Draw Regs V 3 limit) := by
  have law := ((Sample.Recorded.trial_law Draw Regs V 3 limit).symm.map Prod.snd).map Prod.snd
  rw [expRuns,expRuns]
  refine tsum_congr fun k => congrArg ((k : ℝ≥0∞) * ·) ?_
  rw [law.prEvent_eq]
  simp only [Functor.map_map]
  rfl

end DeviceBinding.SharpDate.Bridge
