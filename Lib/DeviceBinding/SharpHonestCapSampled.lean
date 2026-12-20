-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCapSupport
import DeviceBinding.SharpReplayForward

/-! Operational four-run limit for the same sampled issuer, prior and
covered plan. Applying the limit changes only the replay counter. -/

namespace DeviceBinding.SharpDate.Honest.Online.Registration
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 100000
set_option maxRecDepth 8192

variable {Raw : Type} (R : Registration Raw) (plan : Plan Raw)

private theorem clipped_limit {X Y : ProbComp (Keyed.Live.Run Raw)}
    (law : X =ᵈ clipRun <$> Y)
    {z : Keyed.Live.Run Raw} (hz : z ∈ support X) : counter z.2 ≤ 4 := by
  rw [support_eq_of_evalDistEq law,support_map] at hz
  obtain ⟨y,_,rfl⟩ := hz
  change min y.2.1.2.2.2 4 ≤ 4
  exact Nat.min_le_right _ 4

variable [DecidableEq Address]

theorem sampled_clipped (coverage : ∀ params, R.Installed params → R.Covered plan params) :
    R.sampled (R.cappedHolder plan) =ᵈ clipRun <$> R.sampled (R.replayHolder plan) := by
  rw [sampled,sampled,map_bind]
  apply EvalDistEq.bind_right
  intro k
  let q := R.parameters k
  obtain ⟨v,hv⟩ := coverage _ (R.installed k)
  dsimp only
  rw [Replay.challenge_at q k (R.policy q) (R.cappedHolder plan)
        (capClient q (R.policy q) (plan.range q) plan.hash R.cyclic
          (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)) rfl,
      Replay.challenge_at q k (R.policy q) (R.replayHolder plan)
        (replayClient q (R.policy q) (plan.range q) plan.hash R.cyclic
          (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)) rfl]
  have law := (client_clipped q k (R.policy q) (plan.range q) plan.hash R.cyclic
    (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)
    v (R.setup k) hv).map (Prod.mk k)
  rw [Functor.map_map] at law ⊢
  exact law

theorem capped_support (coverage : ∀ params, R.Installed params → R.Covered plan params)
    {z : Keyed.Live.Run Raw} (hz : z ∈ support (R.sampled (R.cappedHolder plan))) :
    counter z.2 ≤ 4 :=
  clipped_limit (R.sampled_clipped plan coverage) hz

end DeviceBinding.SharpDate.Honest.Online.Registration
