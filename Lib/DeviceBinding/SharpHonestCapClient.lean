-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpLiveSampled
import DeviceBinding.SharpHonestReplayCost
import DeviceBinding.SharpReplayCapped

/-! A one-call public holder using the operational replay cutoff.
An issuer refusal and a failed wallet guard both spend zero replay runs.
A release permits the original run and three more across all searches. -/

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

def clipOutput (z : ReplayOutput) : ReplayOutput :=
  (z.1,z.2.1,z.2.2.1,min z.2.2.2 4)

def clipRun (z : Keyed.Live.Run Raw) : Keyed.Live.Run Raw :=
  (z.1,clipOutput z.2.1,z.2.2)

variable [DecidableEq Address]

noncomputable def capCapture (n : PluginNonce) (w : Credential) (r : Draw d) :
    ProbComp Captured :=
  if keep p w r.t r.rho then
    save p d n hash initial <$>
      Replay.cappedTrial p d n hash initial (Replay.threeCalls p d n hash cyclic w r) 3 3
  else pure ((none,initial),none,0)

noncomputable def capAnswer (response : Option Signature) (_ : Table) :
    ProbComp ReplayOutput :=
  match response, request policy m pk with
  | some σ, some u => do
    let n ← nonce
    let r ← draws d
    Prod.mk (some n) <$> capCapture p d hash cyclic initial n (credential h u σ) r
  | _, _ => pure (none,(none,initial),none,0)

local notation "K" => capAnswer p policy d hash cyclic m pk h nonce initial

noncomputable def capClient := report (oneRequest m pk) K

local notation "C" => capClient p policy d hash cyclic m pk h nonce initial

theorem cap_client_calls :
    IsQueryBoundP ((C) p) (fun u => u.isRight = true) 1 := by
  apply report_calls
  simp [oneRequest]

namespace Registration

variable (R : Registration Raw) (plan : Plan Raw)

noncomputable def cappedHolder (params : Parameters) :
    OracleComp (SignerSpec Raw) ReplayOutput :=
  let q := R.forIssuer params.issuer
  capClient q (R.policy q) (plan.range q) plan.hash R.cyclic (plan.raw q)
    (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q) q

theorem capped_calls (params : Parameters) :
    IsQueryBoundP (R.cappedHolder plan params) (fun u => u.isRight = true) 1 :=
  cap_client_calls (R.forIssuer params.issuer) _ _ _ R.cyclic _ _ _ _ _

end Registration

end DeviceBinding.SharpDate.Honest.Online
