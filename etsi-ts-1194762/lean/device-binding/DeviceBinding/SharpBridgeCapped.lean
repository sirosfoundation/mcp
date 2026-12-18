-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgePacket

/-! Forgetting monitored siblings and the counter in the honest stopped client
preserves the full trial, even if issuance refuses or the wallet stops. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} [DecidableEq Address] (R : Registration Raw) (plan : Plan Raw)
    (k : BLSScalarˣ)

theorem capped_original (ok : R.Covered plan (R.parameters k)) :
    let p := R.parameters k
    (fun z => (attachReplay z).1) <$> challenge p k (R.policy p) (R.cappedHolder plan) =ᵈ
      Honest.trial p (plan.range p) plan.hash R.cyclic k (R.policy p)
        (plan.raw p) (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p) := by
  let q := R.parameters k
  obtain ⟨v,hv⟩ := ok
  dsimp only
  rw [Replay.challenge_at q k (R.policy q) (R.cappedHolder plan)
        (capClient q (R.policy q) (plan.range q) plan.hash R.cyclic
          (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)) rfl]
  refine ((client_clipped q k (R.policy q) (plan.range q) plan.hash R.cyclic
    (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)
    v (R.setup k) hv).map _).trans ?_
  rw [Functor.map_map]
  exact replay_original q k (R.policy q) (plan.range q) plan.hash R.cyclic
    (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)

end DeviceBinding.SharpDate.Bridge
