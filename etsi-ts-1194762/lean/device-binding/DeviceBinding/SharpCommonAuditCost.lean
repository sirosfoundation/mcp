-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCommonReplayPass
import DeviceBinding.SharpCommonAuditProjection
import DeviceBinding.SharpHonestLiveFour

/-! The two-signing audit starts with an empty logical table. Only an
accepted original costs four complete replay runs. Signing refusals and
wallet stops cost zero runs, irrespective of the selected presenter. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

open Privacy.Sampled (Scope Inputs good)

variable {Raw : Type} [DecidableEq Address]

section Fixed
variable (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (side : Bool)
local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point

theorem auditReal_count (setup : Setup p x)
    (left : Cleared p d policy i) (right : Cleared p d policy j)
    {z} (hz : z ∈ support (auditReal p d hash cyclic x policy i j nonce side)) :
    (ReachedWith Passed z.1 → z.2.2 = 4) ∧ (¬ ReachedWith Passed z.1 → z.2.2 = 0) := by
  rw [auditReal_law,mem_support_bind_iff] at hz
  obtain ⟨e,_,he⟩ := hz
  rw [mem_support_bind_iff] at he
  obtain ⟨f,_,hf⟩ := he
  by_cases miss : I e = none ∨ J f = none
  · rw [audit_refused p d hash cyclic x policy i j nonce side e f miss,
      support_pure,Set.mem_singleton_iff] at hf
    subst z
    simp [ReachedWith]
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (fun h => miss (Or.inl h))
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (fun h => miss (Or.inr h))
  obtain ⟨_,ui,wi⟩ := row_ready p d x policy setup i left e ha
  obtain ⟨_,uj,wj⟩ := row_ready p d x policy setup j right f hb
  rw [audit_issued p d hash cyclic x policy i j nonce side e f a b ha hb ui uj,
    mem_support_bind_iff] at hf
  obtain ⟨n,_,hw⟩ := hf
  rw [support_map] at hw
  obtain ⟨v,hv,rfl⟩ := hw
  let w := choose (signedRow i a) (signedRow j b) side
  have ready : Ready p d w x := by
    cases side
    · exact wi
    · exact wj
  have yes := audited_passed_iff p d n hash cyclic w x ready hv
  have count := audited_count p d n hash cyclic w x ready hv
  simp only [ReachedWith,evidence,ledger_log,ha,hb,Option.toList_some,
    List.cons_append,List.nil_append,List.length_cons,List.length_nil,yes]
  by_cases on : v.2.1.isSome = true <;> simp [on,count]

end Fixed

variable (s : Scope) (R : Registration Raw) (i j : Inputs Raw) (side : Bool)
    (admission : ∀ p, R.Installed p → good s R i p ∧ good s R j p)
include admission
local notation "A" => sampleAudit s R i j side

theorem sampleAudit_count {z} (hz : z ∈ support A) :
    (ReachedWith Passed z.1 → z.2.2 = 4) ∧ (¬ ReachedWith Passed z.1 → z.2.2 = 0) := by
  rw [sampleAudit_law,mem_support_bind_iff] at hz
  obtain ⟨k,_,hr⟩ := hz
  let p := R.parameters k
  obtain ⟨l,r⟩ := admission p (R.installed k)
  exact auditReal_count p (s.range p) s.hash R.cyclic k (R.policy p) (holderAt i p)
    (holderAt j p) (s.nonce p) side (R.setup k) l r hr

theorem sampleAudit_count_iff {z} (hz : z ∈ support A) :
    (z.2.2 = 4 ↔ ReachedWith Passed z.1) ∧ (z.2.2 = 0 ↔ ¬ ReachedWith Passed z.1) := by
  obtain ⟨yes,no⟩ := sampleAudit_count s R i j side admission hz
  by_cases on : ReachedWith Passed z.1
  · simp [on,yes on]
  · simp [on,no on]

/-- The prior field of the supplied scope is unused by sampleAudit.
Project specifically to the ordinary empty-table program. -/
theorem sampleAudit_mean :
    completeRuns A (fun z => z.2.2) = 4 * (1 - fee) ^ 4 := by
  let empty := {s with prior := fun _ _ => none}
  have rate := (sampled_rates side empty R i j admission).2
  rw [← (sampleAudit_project empty R i j side (fun _ _ => rfl)).prEvent_eq,prEvent_map] at rate
  rw [average_four A _ (fun z => ReachedWith Passed z.1)
    (fun z hz => sampleAudit_count s R i j side admission hz)]
  exact congrArg ((4 : ℝ≥0∞) * ·) rate

end DeviceBinding.SharpDate.Honest.Online.Common
