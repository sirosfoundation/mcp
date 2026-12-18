-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorTwoRequests

/-! A prior hit is a supported release with a positive run count and a passing verifier, but it cannot return a complete set of siblings. Its unfiltered mass is exactly that of the corresponding ordinary observation. -/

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

omit [DecidableEq Address] in
theorem FirstMatch.fresh (side : Bool) {z} (h : FirstMatch s R i j side z) :
    FreshView s.hash z.1 := by
  obtain ⟨k,_,_,_,_,n,v,u,_,entry,_,_,_,_,_,shown,_,_,_,read,_,fresh,_,_⟩ := h
  have packet : v.1.2.1 = some u.1.1 := by
    have eq := congrArg (Option.map Prod.fst) read
    simpa [retain,Option.map_map,Function.comp_def] using eq
  rw [FreshView,shown,entry]
  exact ⟨u.1.1,packet,fresh⟩

include ok

theorem on_touch (side : Bool) {z} (hz : z ∈ support (T side))
    (hit : Touched s.hash z.1) :
    ReachedWith Passed z.1 ∧ 0 < z.2.2 ∧ ¬ Complete z ∧ (display z).2.2 = false := by
  have ho : z.1 ∈ support (sampled s R i j side) := by
    rw [← support_eq_of_evalDistEq (sampleAudit_project s R i j side),support_map]
    exact ⟨z,hz,rfl⟩
  obtain ⟨yes,no⟩ := (touched_iff s R i j ok side ho).mp hit
  have miss : ¬ FirstMatch s R i j side z := fun h =>
    no (FirstMatch.fresh s R i j side h)
  refine ⟨yes,(count s R i j ok side hz).2.2.mpr yes,
    fun h => miss ((first_iff s R i j ok side hz).mpr h),?_⟩
  exact Bool.eq_false_iff.mpr (fun h => miss ((bit s R i j ok side hz).mp h))

theorem contact_projection (side : Bool) :
    Pr{let z ← T side}[Touched s.hash z.1 ∧ ReachedWith Passed z.1 ∧ ¬ Complete z] =
      Pr{let z ← sampled s R i j side}[Touched s.hash z] := by
  rw [← (sampleAudit_project s R i j side).prEvent_eq,prEvent_map]
  apply prEvent_congr_of_support
  intro z hz
  refine ⟨And.left,fun h => ?_⟩
  have yes := on_touch s R i j ok side hz h
  exact ⟨h,yes.1,yes.2.2.1⟩

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
