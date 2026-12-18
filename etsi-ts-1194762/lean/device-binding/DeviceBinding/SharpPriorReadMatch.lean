-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorSimulation
import DeviceBinding.SharpPriorReadDistance

/-! The bit added to the issuer view after the public lookup list checks the first matching signed pair. Each list item, prior response, registration, signing attempt and secret witness in this proof refers to the same original run. -/

namespace DeviceBinding.SharpDate.Privacy.ReadList
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec

open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Sampled Honest.Online Keyed Keyed.Live _root_.DeviceBinding.SharpDate.Profile
open Common.Prior (FirstMatch record record_matches)
variable {Raw I : Type} [DecidableEq Address] (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (i j : Inputs Raw) (path : Lookups.ListAt)
    (left : admitted reg (Prefix.scope r (fun _ => none)) i)
    (right : admitted reg (Prefix.scope r (fun _ => none)) j)
local notation "U" => Prefix.scope r
include left right

/-- At every supported invocation the bit concerns precisely the selected
credential in the very same audit after the actual earlier replies. -/
theorem readAt_matches (u : I) (k : BLSScalarˣ) (hk : k ∈ support Honest.Online.keys)
    (initial : Honest.Table) (side : Bool) {w : Common.AuditView Raw}
    (hw : w ∈ support (Common.Prior.auditAtKey (U initial) (reg u) i j side k)) :
    (record w).2 = some (w.2.2,true) ↔ FirstMatch (U initial) (reg u) i j side w := by
  have ok : Common.Eligibility.AdmittedWhenSignable (reg u) i j (U initial) :=
    fun p hp _ => ⟨left u p hp,right u p hp⟩
  apply record_matches (U initial) (reg u) i j ok side
  rw [Common.Prior.sampleAudit_law,mem_support_bind_iff]
  exact ⟨k,hk,hw⟩

theorem readAudit_support (side : Bool) {z} (hz : z ∈ support (readAudit draw reg r i j path side)) :
    ∃ (u : I) (k : BLSScalarˣ) (a : List FieldWord × Honest.Table) (w : Common.AuditView Raw),
      u ∈ support draw ∧ k ∈ support Honest.Online.keys ∧
      a ∈ support (Lookups.read path ((reg u).parameters k)) ∧
      w ∈ support (Common.Prior.auditAtKey (U a.2) (reg u) i j side k) ∧
      z = (a,reg u,k,record w) ∧
      (z.2.2.2.2 = some (w.2.2,true) ↔ FirstMatch (U a.2) (reg u) i j side w) := by
  rw [readAudit,AfterKey.after,mem_support_bind_iff] at hz
  obtain ⟨u,hu,h⟩ := hz
  rw [mem_support_bind_iff] at h
  obtain ⟨k,hk,h⟩ := h
  rw [mem_support_bind_iff] at h
  obtain ⟨a,ha,h⟩ := h
  rw [support_map] at h
  obtain ⟨out,hout,rfl⟩ := h
  rw [support_map] at hout
  obtain ⟨w,hw,rfl⟩ := hout
  exact ⟨u,k,a,w,hu,hk,ha,hw,rfl,readAt_matches reg r i j left right u k hk a.2 side hw⟩

end DeviceBinding.SharpDate.Privacy.ReadList
