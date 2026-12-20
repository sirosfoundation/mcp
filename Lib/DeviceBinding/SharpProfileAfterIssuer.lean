-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileAfterScore

/-! Two actual signing requests in a common issuer view, including
both attempts and the whole earlier cache. No tape representation
of the randomized lookup is needed for this equality. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace AfterKey

variable {Raw I H T : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (read : Parameters → ProbComp (H × Table)) (coins : ProbComp T)
    (prepare : T → Parameters → H × Table)

    (r : Rules) (i j : Inputs Raw) [DecidableEq Address]
local notation "S" => scope r prepare
local notation "U" => Prefix.scope r

noncomputable def both (side : Bool) :=
  after draw reg read (fun R k prior => Common.atKey (U prior) R i j side k)

theorem issuer_equal (ok : admitted reg (Prefix.scope r (fun _ => none)) i)
    (other : admitted reg (Prefix.scope r (fun _ => none)) j) :
    both draw reg read r i j false =ᵈ both draw reg read r i j true := by
  unfold both after
  apply EvalDistEq.bind_right
  intro u
  dsimp only
  apply EvalDistEq.bind_right
  intro k
  apply EvalDistEq.bind_right
  intro a
  apply EvalDistEq.map
  let R := reg u
  let p := R.parameters k
  exact Common.real_prior p (r.range p) r.hash R.cyclic k (R.policy p)
    (Common.holderAt i p) (Common.holderAt j p)
    ((U a.2).nonce p) a.2 (R.setup k)
    (ok u p (R.installed k)) (other u p (R.installed k))

theorem issuer_calls (prior : Table) (u : I) (side : Bool) (p : Parameters) :
    IsQueryBoundP (Common.registered (U prior) (reg u) i j side p)
      (fun a => a.isRight = true) 2 :=
  Common.registered_calls (U prior) (reg u) i j side p

end AfterKey

end DeviceBinding.SharpDate.Profile
