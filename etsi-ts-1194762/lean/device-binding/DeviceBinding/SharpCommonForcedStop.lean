-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCommonAuditClient
import DeviceBinding.SharpHonestCommonRelease

/-! If no pair of signing draws succeeds, the two real calls still
appear in the ledger. Neither a nonce nor a presentation is returned,
and no replay occurs. No eligibility premise is used. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

variable {Raw : Type} [DecidableEq Address]
    (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (side : Bool)
local notation "A" => auditReal p d hash cyclic x policy i j nonce side
local notation "E" => (fun _ : Address => (none : Option FieldWord))

variable (h : ∀ e f, issue p x policy i.raw i.point e = none ∨ issue p x policy j.raw j.point f = none)
include h

theorem forced_ledger {z} (hz : z ∈ support A) :
    ∃ e f, z = ((evidence p d x policy E (receipts p x policy i j e f)
      (ledger i j e f),none),none,0) := by
  rw [auditReal_law,mem_support_bind_iff] at hz
  obtain ⟨e,_,he⟩ := hz
  rw [mem_support_bind_iff] at he
  obtain ⟨f,_,hf⟩ := he
  rw [audit_refused p d hash cyclic x policy i j nonce side e f (h e f),
    support_pure,Set.mem_singleton_iff] at hf
  exact ⟨e,f,hf⟩

theorem forced_stop {z} (hz : z ∈ support A) :
    z.1.2 = none ∧ (z.1.1.replies.1 = none ∨ z.1.1.replies.2 = none) ∧
    z.2.1 = none ∧ z.2.2 = 0 := by
  obtain ⟨e,f,rfl⟩ := forced_ledger p d hash cyclic x policy i j nonce side h hz
  refine ⟨rfl,?_,rfl,rfl⟩
  rcases h e f with hi | hj
  · left
    simp [evidence,receipts,reply,entry,Holder.ask,hi]
  · right
    simp [evidence,receipts,reply,entry,Holder.ask,hj]

theorem forced_rates :
    Pr{let z ← A}[ReachedWith (fun _ => True) z.1] = 0 ∧
    Pr{let z ← A}[ReachedWith Passed z.1] = 0 ∧
    Pr{let z ← A}[Complete z] = 0 := by
  have off (test : Privacy.Full → Prop) : Pr{let z ← A}[ReachedWith test z.1] = 0 := by
    rw [prEvent_eq_zero_iff]
    intro z hz
    have miss := (forced_stop p d hash cyclic x policy i j nonce side h hz).1
    simp [ReachedWith,miss]
  refine ⟨off _,off _,?_⟩
  rw [prEvent_eq_zero_iff]
  intro z hz
  have absent := (forced_stop p d hash cyclic x policy i j nonce side h hz).2.2.1
  simp [Complete,absent]

end DeviceBinding.SharpDate.Honest.Online.Common
