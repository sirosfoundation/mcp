-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecTrial
import DeviceBinding.SharpVecGuard

/-! Exact honest rates. There are N independently blinded commitments,
one independent shift and one independent signing exponent. The two
rerandomizers are sampled as units. Refusals happen before the nonce.
Wallet stops after issuance preserve the successful row. -/

namespace DeviceBinding.SharpVec.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee cancellation)
open SharpDate.Honest.Online.Common (gated_rate)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem fixed {A B : Type} (src : ProbComp A) (next : A → ProbComp B)
    (test : B → Prop) (value : ℝ≥0∞)
    (law : ∀ a, Pr{let b ← next a}[test b] = value) :
    Pr{let b ← src >>= next}[test b] = value := by
  rw [prEvent_bind_eq_tsum]
  simp_rw [law]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Credential L) (x : BLSScalar)

include cyclic in
theorem guard_exact (base : p.bases.holderBase ≠ 0) :
    Pr{let r ← draws p}[keep p w r.t r.rho = true] = (1 - fee) ^ (N + 1) := by
  unfold draws
  refine Guard.preparation (fun i => w.value (p.layout.pos i) • p.bases.pg.Y0)
    _ cyclic w.holder _ base _ _ (fun rho b r hr => ?_)
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := hr
  exact decide_eq_true_iff

variable [DecidableEq (Address L N D)] (start : Table L N D)

theorem wallet_exact (ok : Ready p w x) :
    Pr{let z ← threeRead p n hash cyclic w start}[Accepted p n hash x z] =
      (1 - fee) ^ (N + 1) := by
  unfold threeRead
  refine (gated_rate _ _ (fun r => keep p w r.t r.rho = true) _ 1 ?_ ?_).trans ?_
  · intro r hr
    exact prEvent_eq_one_of_forall_mem_support _ _ fun z hz =>
      (succeeds_iff p n hash cyclic w x r start ok hz).mpr hr
  · intro r hr
    exact prEvent_eq_zero_of_forall_mem_support _ _ fun z hz =>
      mt (succeeds_iff p n hash cyclic w x r start ok hz).mp hr
  · rw [mul_one,guard_exact p cyclic w ok.setup.holderBase]

variable {Raw : Type} (policy : Policy L Raw) (m : Fin L → Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce)
    (setup : Setup p x) (ok : Admissible p policy m pk h)

local notation "T" => trial p hash cyclic x policy m pk h nonce start
local notation "I" => issue p x policy m pk

include setup ok

theorem success_exact :
    Pr{let z ← T}[Success p hash x policy m pk z] = (1 - fee) ^ (N + 2) := by
  unfold trial
  refine Guard.signed x (N + 1) _ _ ?_ ?_
  · intro e good
    have issued : I e ≠ none := mt (issue_iff p x policy m pk h setup ok e).mp good
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp issued
    have ready := (ready_of_issue p x policy m pk h setup ok e ha).2
    have log := (exact_entry p x policy m pk e ha).2
    rw [ha]
    simp only [afterIssue]
    apply fixed
    intro k
    rw [prEvent_map]
    refine (prEvent_congr _ _ _ (fun z => ?_)).trans
      (wallet_exact p k hash cyclic _ x start ready)
    refine ⟨?_,recorded_success p hash x policy m pk a k z log⟩
    rintro ⟨_,j,_,_,hj,yes,_⟩
    have eq : k = j := Option.some.inj hj
    subst j
    exact yes
  · intro e denied
    rw [(issue_iff p x policy m pk h setup ok e).mpr denied]
    simp [Success,stopped]

theorem failure_exact :
    Pr{let z ← T}[¬ Success p hash x policy m pk z] = 1 - (1 - fee) ^ (N + 2) := by
  rw [prEvent_not_eq_one_sub,success_exact p hash cyclic x start policy m pk h nonce setup ok]

theorem refusal_exact :
    Pr{let z ← T}[z.nonce = none ∧ z.log = [] ∧ z.result = (none,start)] = fee := by
  unfold trial
  refine (gated_rate _ _ (fun e => x + e = 0) _ 1 ?_ ?_).trans ?_
  · intro e denied
    rw [(issue_iff p x policy m pk h setup ok e).mpr denied]
    simp [stopped]
  · intro e good
    have issued : I e ≠ none := mt (issue_iff p x policy m pk h setup ok e).mp good
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp issued
    rw [ha]
    simp only [afterIssue]
    apply fixed
    intro k
    simp [recorded]
  · rw [cancellation,mul_one]

theorem abort_exact :
    Pr{let z ← T}[z.nonce ≠ none ∧ z.log ≠ [] ∧ z.result = (none,start)] =
      (1 - fee) * (1 - (1 - fee) ^ (N + 1)) := by
  unfold trial
  refine (gated_rate _ _ (fun e => ¬ x + e = 0) _ (1 - (1 - fee) ^ (N + 1)) ?_ ?_).trans ?_
  · intro e good
    have issued : I e ≠ none := mt (issue_iff p x policy m pk h setup ok e).mp good
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp issued
    have ready := (ready_of_issue p x policy m pk h setup ok e ha).2
    rw [ha]
    simp only [afterIssue]
    apply fixed
    intro k
    rw [prEvent_map,← wallet_exact p k hash cyclic _ x start ready,
      ← prEvent_not_eq_one_sub]
    refine prEvent_congr_of_support _ _ _ (fun z hz => ?_)
    obtain ⟨_,pass,stop⟩ := release_iff p k hash cyclic _ x start ready hz
    rw [← pass,ne_eq,not_not]
    simp only [recorded,Option.some_ne_none,ne_eq,List.cons_ne_nil,not_false_eq_true,
      true_and,Prod.ext_iff]
    exact and_iff_left_of_imp stop
  · intro e denied
    rw [(issue_iff p x policy m pk h setup ok e).mpr (not_not.mp denied)]
    simp [stopped]
  · rw [prEvent_not_eq_one_sub,cancellation]

end DeviceBinding.SharpVec.Honest
