-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestPriorCost
import DeviceBinding.SharpHonestReplayCost

/-! Any initial cache, actual holder and sampled issuer. The run cost
in expectation is at most four times the probability of release. This
counts every trial, including both ways to stop and all replay failures. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal Rewinding

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) [DecidableEq Address] (start : Table)

theorem capture_prior_cost (w : Credential) (n : PluginNonce) (r : Draw d) :
    let C := capture p d n hash cyclic w r start
    completeRuns C (fun z => z.2.2) ≤ 4 * Pr{let z ← C}[z.2.1 ≠ none] := by
  dsimp only [capture]
  split
  · let P := Replay.threeCalls p d n hash cyclic w r
    have budget := Replay.HonestRun.prior_cost p d n hash cyclic w r start
    rw [completeRuns_map,completeRuns,expRuns_eq_expectedCalls]
    have same := expectedCalls_map_output (fun _ => ()) (Replay.trial p d n hash start P 3)
    refine same.le.trans ?_
    rw [← expRuns_eq_expectedCalls,prEvent_map]
    simpa [save] using budget
  · rw [completeRuns_stop (A := Captured) ((none,start),none,0) (fun z => z.2.2) rfl]
    exact zero_le

local notation "S" => scored p d hash cyclic x policy m pk h nonce start

theorem scored_prior_cost :
    completeRuns S (fun z => z.1.2.2) ≤ 4 * Pr{let z ← S}[z.1.2.1 ≠ none] := by
  unfold scored
  apply completeRuns_bind (X := ($ᵗ BLSScalar)) (B := Scored Raw d)
  intro e
  cases issue p x policy m pk e with
  | none =>
    rw [completeRuns_stop (A := Scored Raw d) ((stopped start,none,0),none) (fun z => z.1.2.2) rfl]
    exact zero_le
  | some a =>
    apply completeRuns_bind (X := nonce) (B := Scored Raw d)
    intro n
    apply completeRuns_bind (X := (draws d)) (B := Scored Raw d)
    intro r
    rw [completeRuns_map,prEvent_map]
    exact capture_prior_cost p d hash cyclic start (credential h a.input a.reply) n r


namespace Online.Registration

variable (R : Registration Raw) (plan : Plan Raw)

local notation "M" => R.sampled (R.replayHolder plan)

theorem sampled_prior_cost :
    completeRuns M (fun z => counter z.2) ≤ 4 * Pr{let z ← M}[released z.2] := by
  unfold sampled
  apply completeRuns_bind (X := keys)
  intro key
  rw [completeRuns_map,prEvent_map]
  let q := R.parameters key
  have B : completeRuns (R.monitoredAt plan key) (fun z => z.2.2) ≤
      4 * Pr{let z ← R.monitoredAt plan key}[z.2.1 ≠ none] := by
    simp only [monitoredAt,monitored,completeRuns_map,prEvent_map]
    exact scored_prior_cost q (plan.range q) plan.hash R.cyclic key (R.policy q)
      (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)
  rw [← R.replay_at plan key,completeRuns_map,prEvent_map] at B
  exact B

theorem sampled_prior_budget
    (coverage : ∀ params, R.Installed params → R.Covered plan params) :
    completeRuns M (fun z => counter z.2) ≤ 4 * (1 - fee) ^ 3 := by
  refine (R.sampled_prior_cost plan).trans ?_
  rw [← R.sampled_replay_exact plan coverage]
  apply le_of_eq
  apply congrArg ((4 : ℝ≥0∞) * ·)
  refine prEvent_congr_of_support _ _ _ (fun z hz => ?_)
  rw [sampled,mem_support_bind_iff] at hz
  obtain ⟨key,_,step⟩ := hz
  rw [support_map] at step
  obtain ⟨y,hy,rfl⟩ := step
  let q := R.parameters key
  obtain ⟨v,hv⟩ := coverage _ (R.installed key)
  have sup : attachReplay y ∈ support (R.monitoredAt plan key) := by
    rw [← R.replay_at plan key,support_map]
    exact ⟨y,hy,rfl⟩
  simp only [monitoredAt,monitored,support_map] at sup
  obtain ⟨a,ha,eq⟩ := sup
  dsimp only [released]
  rw [← eq]
  exact release_success q (plan.range q) plan.hash R.cyclic key (R.policy q)
    (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)
    v (R.setup key) hv ha

end Online.Registration

end DeviceBinding.SharpDate.Honest
