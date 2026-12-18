-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpEligibilityKeys
import DeviceBinding.SharpPrivacyAuditRefusal

/-! On an install where both requests could succeed, the holder and
range promises still matter. A forced refusal needs neither promise.
The joint display has exactly the same presentation simulator in both
cases. Signing the two requests remains part of the real experiment. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Eligibility
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Privacy.SameDateShow (display publicDisplay admitted_display forced_display)

variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw)
    (i j : Inputs Raw)
local notation "T" => sampleAudit s R i j
variable (ok : AdmittedWhenSignable R i j s)

omit [DecidableEq Address] in
theorem signable_of_good (p : Parameters) (hp : R.Installed p) (admit : good s R i p) :
    CanSign p (R.policy p) (holderAt i p) := by
  obtain ⟨k,_,rfl⟩ := (R.installed_iff p).mp hp
  obtain ⟨v,hv⟩ := admit
  exact ⟨_,request_eq _ _ _ _ _ _ _ v (R.setup k) hv,hv.numerator⟩

omit [DecidableEq Address] in
theorem all_keys (cover : ∀ p, R.Installed p → good s R i p ∧ good s R j p) :
    AdmittedWhenSignable R i j s ∧ mass R i j = 1 := by
  refine ⟨fun p hp _ => cover p hp,prEvent_eq_one_of_forall_mem_support _ _ (fun k _ => ?_)⟩
  have hp := R.installed k
  obtain ⟨l,r⟩ := cover _ hp
  exact ⟨signable_of_good s R i _ hp l,signable_of_good s R j _ hp r⟩

include ok

theorem display_law (side : Bool) :
    display <$> T side =ᵈ (simulated s R i j >>= publicDisplay s.hash) := by
  rw [sampleAudit_law,simulated,map_bind,bind_assoc]
  refine EvalDistEq.bind_right _ fun k => ?_
  let p := R.parameters k
  by_cases can : BothSignable R i j p
  · obtain ⟨l,r⟩ := ok p (R.installed k) can
    exact admitted_display p (s.range p) s.hash R.cyclic k (R.policy p) (holderAt i p)
      (holderAt j p) (s.nonce p) side (R.setup k) l r
  · exact forced_display p (s.range p) s.hash R.cyclic k (R.policy p) (holderAt i p)
      (holderAt j p) (s.nonce p) side (forced p R i j k can)

end DeviceBinding.SharpDate.Honest.Online.Common.Eligibility
