-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeLift
import DeviceBinding.SharpBridgeRead

/-! A public post-issuance client. Its wallet holds the holder scalar and
raw record. No issuer exponent, hidden signing state or successful log
is given to the client. The packet used at a refusal is fixed up front. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Profile.Lookups (State)
variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential)

noncomputable def random (dummy : Packet) : Replay.Prover :=
  sample (Honest.draws d) (fixed p d n hash cyclic w dummy)

variable {Raw : Type} (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt)

theorem random_calls :
    IsQueryBoundP (random p d n hash cyclic w dummy) (fun u => u.isRight = true) 3 := by
  apply sample_calls
  intro t
  unfold fixed
  split
  · exact Replay.three_budget p d n hash cyclic w t
  · exact isQueryBoundP_pure _ _ _

noncomputable def prover (params : Parameters) (st : State) (tag : Replay.Nonce32) :
    Replay.Prover :=
  let q := R.forIssuer params.issuer
  match st.2, Honest.request (R.policy q) (i.raw q) (i.point q) with
  | some σ, some u => random q (r.range q) (Replay.nonce32 tag) r.hash R.cyclic
      (Honest.credential (i.holder q) u σ) dummy
  | _, _ => pure (stop dummy)

noncomputable def strategy := Profile.install r (Profile.Lookups.client path i)
    (prover R r i dummy)

theorem calls (st : State) (tag : Replay.Nonce32) :
    IsQueryBoundP (prover R r i dummy p st tag) (fun u => u.isRight = true) 3 := by
  unfold prover
  dsimp only
  split
  · apply random_calls
  · exact isQueryBoundP_pure _ _ _

theorem decorated_calls (st : State) (tag : Replay.Nonce32) :
    IsQueryBoundP (Replay.augmented p (r.range p) (Replay.nonce32 tag) r.hash
      (prover R r i dummy p st tag)) (· matches .inr _) 6 :=
  Replay.calls p _ _ _ _ 3 (calls p R r i dummy st tag)

end DeviceBinding.SharpDate.Bridge
