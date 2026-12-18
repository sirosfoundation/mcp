-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorSample
import DeviceBinding.SharpPriorRefusal
import DeviceBinding.SharpEligibilityKeys

/-! Two real signing calls and one choice of holder, retaining the actual fixed prior. The count and bit can be sampled from the ordinary observation. Issuance remains real and no hit is censored. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Privacy.SameDateShow (display auditObserve IssuerView)
open Eligibility (AdmittedWhenSignable BothSignable forced mass)
variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw)
    (i j : Inputs Raw)
local notation "T" => sampleAudit s R i j
variable (ok : AdmittedWhenSignable R i j s)
open Privacy.SameDateShow.Prior (forced_display forced_equal publicDisplay)
include ok

theorem display_law (side : Bool) :
    display <$> T side =ᵈ (sampled s R i j side >>= publicDisplay s.hash) := by
  rw [sampleAudit_law,sampled_law,map_bind,bind_assoc]
  refine EvalDistEq.bind_right _ fun k => ?_
  let p := R.parameters k
  by_cases can : BothSignable R i j p
  · obtain ⟨l,r⟩ := ok p (R.installed k) can
    exact Privacy.SameDateShow.Prior.display_law p (s.range p) s.hash R.cyclic k
      (R.policy p) (holderAt i p) (holderAt j p) (s.nonce p) (s.prior p) side (R.setup k) l r
  · exact forced_display p (s.range p) s.hash R.cyclic k (R.policy p) (holderAt i p)
      (holderAt j p) (s.nonce p) (s.prior p) side (forced p R i j k can)

theorem choices :
    display <$> T false =ᵈ display <$> T true := by
  rw [sampleAudit_law,sampleAudit_law,map_bind,map_bind]
  refine EvalDistEq.bind_right _ fun k => ?_
  let p := R.parameters k
  by_cases can : BothSignable R i j p
  · obtain ⟨l,r⟩ := ok p (R.installed k) can
    exact Privacy.SameDateShow.Prior.real_equal p (s.range p) s.hash R.cyclic k (R.policy p) (holderAt i p)
      (holderAt j p) (s.nonce p) (s.prior p) (R.setup k) l r
  · exact forced_equal p (s.range p) s.hash R.cyclic k (R.policy p) (holderAt i p)
      (holderAt j p) (s.nonce p) (s.prior p) (forced p R i j k can)

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
