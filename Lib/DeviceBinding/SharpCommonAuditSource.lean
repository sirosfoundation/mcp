-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCommonPair
import DeviceBinding.SharpCommonSampleAudit

/-! Source of a completed audit. Both real signatures are in the log in
call order. The nonce and the replayed wallet occur only after those calls.
A refusal or a failed guard cannot supply the private readout. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (side : Bool) [DecidableEq Address]
local notation "E" => (fun _ : Address => (none : Option FieldWord))
local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point
local notation "Next" => auditProceed p d hash cyclic policy i j nonce side
local notation "Coins" => auditCoins p d hash cyclic x policy i j nonce side
local notation "Actual" => auditReal p d hash cyclic x policy i j nonce side

theorem audit_source (setup : Setup p x)
    (left : Cleared p d policy i) (right : Cleared p d policy j)
    {z} (hz : z ∈ support Actual) (done : Complete z) :
    ∃ (e f : BLSScalar) (a b : Entry Raw) (n : PluginNonce) (v : Audited) (u : Replay.Saved),
      I e = some a ∧ J f = some b ∧
      AlignedRow p d x policy i a ∧ AlignedRow p d x policy j b ∧
      n ∈ support nonce ∧
      v ∈ support (audited p d n hash cyclic (choose (signedRow i a) (signedRow j b) side)) ∧
      v.2.1 = some u ∧ u.2 ≠ none ∧
      z = ((⟨p,d,x,ledger i j e f,(some a.reply,some b.reply),[a,b],E⟩,
        some (n,Privacy.scored p d n hash x v.1)),v.2) := by
  rw [auditReal_law,mem_support_bind_iff] at hz
  obtain ⟨e,_,he⟩ := hz
  rw [mem_support_bind_iff] at he
  obtain ⟨f,_,hf⟩ := he
  have issued : ¬ (I e = none ∨ J f = none) := by
    intro miss
    rw [audit_refused p d hash cyclic x policy i j nonce side e f miss,
      support_pure,Set.mem_singleton_iff] at hf
    subst z
    simp [Complete] at done
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (fun h => issued (Or.inl h))
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (fun h => issued (Or.inr h))
  have l := aligned_row p d x policy setup i left e ha
  have r := aligned_row p d x policy setup j right f hb
  rw [audit_issued p d hash cyclic x policy i j nonce side e f a b ha hb l.requested r.requested,
    mem_support_bind_iff] at hf
  obtain ⟨n,hn,hw⟩ := hf
  rw [support_map] at hw
  obtain ⟨v,hv,rfl⟩ := hw
  obtain ⟨u,hu,good⟩ := done
  refine ⟨e,f,a,b,n,v,u,ha,hb,l,r,hn,hv,hu,good,?_⟩
  simp only [evidence,ledger_log,ha,hb,Option.toList_some,List.cons_append,List.nil_append]

end DeviceBinding.SharpDate.Honest.Online.Common
