-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCaptureCost
import DeviceBinding.SharpHonestReplaySampled

/-! Average replay budget for the real one-call client. The wallet
stops on all three honest exceptional guards. The budget counts only
complete replay runs, including their original when a packet is made. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) [DecidableEq Address] (start : Table)
    (v : BLSScalar) (setup : Setup p x) (ok : Admissible p d policy m pk h v)

local notation "S" => scored p d hash cyclic x policy m pk h nonce start

include setup ok

theorem release_success {z : Scored Raw d} (hz : z ∈ support S) :
    z.1.2.1 ≠ none ↔ Success p d hash x policy m pk z.1.1 := by
  obtain ⟨e,⟨_,rfl⟩ | ⟨a,n,r,u,hi,_,_,hu,rfl⟩⟩ :=
    scored_support p d hash cyclic x policy m pk h nonce start hz
  · simp [Success,stopped]
  let w := credential h a.input a.reply
  have ready := (ready_of_issue p d x policy m pk h v setup ok e hi).2
  have log := (exact_entry p x policy m pk e hi).2
  have reads := capture_reads p d n hash cyclic w r start hu
  have hs : u.1 ∈ support (readPacket p d n hash cyclic w start r) := by
    rw [← support_eq_of_evalDistEq (capture_original p d n hash cyclic w r start),support_map]
    exact ⟨u,hu,rfl⟩
  change u.2.1 ≠ none ↔ Success p d hash x policy m pk (recorded a n u.1)
  constructor
  · intro retained
    have go : keep p w r.t r.rho = true := by
      by_contra no
      rw [capture,ite_eq_right no,support_pure,Set.mem_singleton_iff] at hu
      exact retained (congrArg (fun c : Captured => c.2.1) hu)
    exact recorded_success p d hash x policy m pk a n u.1 log
      ((succeeds_iff p d n hash cyclic w x r start ready hs).mpr go)
  · rintro ⟨_,_,_,_,_,⟨o,ho,_⟩,_⟩ miss
    exact Option.some_ne_none o (ho.symm.trans (reads.2.1.mp miss))

theorem scored_budget :
    completeRuns S (fun z => z.1.2.2) ≤ 10 * (1 - fee) ^ 3 := by
  refine (scored_cost p d hash cyclic x policy m pk h nonce start).trans ?_
  rw [← scored_success p d hash cyclic x policy m pk h nonce start v setup ok]
  exact le_of_eq (congrArg (fun t => (10 : ℝ≥0∞) * t)
    (prEvent_congr_of_support _ _ _
      (fun z hz => release_success p d hash cyclic x policy m pk h nonce start v setup ok hz)))

end DeviceBinding.SharpDate.Honest

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal

variable {Raw : Type} (p : Parameters) (x : BLSScalar) (policy : Policy Raw)
    (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (m : Raw) (pk : BlsG1) (h : BLSScalar)
    (nonce : ProbComp PluginNonce) (initial : Table)
    [DecidableEq Address]

local notation "P" => replayClient p policy d hash cyclic m pk h nonce initial
local notation "C" => challenge p x policy P

def counter (z : ReplayOutput × Log Raw) : ℕ := (attachReplay z).2.2
def released (z : ReplayOutput × Log Raw) : Prop := (attachReplay z).2.1 ≠ none

theorem replay_cost :
    completeRuns C counter ≤ 10 * Pr{let z ← C}[released z] := by
  have bound := scored_cost p d hash cyclic x policy m pk h nonce initial
  have full : completeRuns (monitored p d hash cyclic x policy m pk h nonce initial)
      (fun z => z.2.2) ≤ 10 * Pr{let z ← monitored p d hash cyclic x policy m pk h nonce initial}[
        z.2.1 ≠ none] := by
    rw [monitored,completeRuns_map,prEvent_map]
    exact bound
  rw [← replay_law,completeRuns_map,prEvent_map] at full
  exact full

theorem replay_honest_cost (v : BLSScalar) (setup : Setup p x)
    (ok : Admissible p d policy m pk h v) :
    completeRuns C counter ≤ 10 * (1 - fee) ^ 3 := by
  have full : completeRuns (monitored p d hash cyclic x policy m pk h nonce initial)
      (fun z => z.2.2) ≤ 10 * (1 - fee) ^ 3 := by
    rw [monitored,completeRuns_map]
    exact scored_budget p d hash cyclic x policy m pk h nonce initial v setup ok
  rw [← replay_law,completeRuns_map] at full
  exact full

namespace Registration

variable (R : Registration Raw) (plan : Plan Raw)

local notation "M" => R.sampled (R.replayHolder plan)

theorem sampled_replay_cost :
    completeRuns M (fun z => counter z.2) ≤ 10 * Pr{let z ← M}[released z.2] := by
  unfold sampled
  apply completeRuns_bind (X := keys)
  intro key
  rw [completeRuns_map,prEvent_map]
  let p := R.parameters key
  exact replay_cost p key (R.policy p) (plan.range p) plan.hash R.cyclic
    (plan.raw p) (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p)

theorem sampled_honest_cost (coverage : ∀ params, R.Installed params → R.Covered plan params) :
    completeRuns M (fun z => counter z.2) ≤ 10 * (1 - fee) ^ 3 := by
  unfold sampled
  apply completeRuns_average (X := keys)
  intro key
  rw [completeRuns_map]
  let p := R.parameters key
  obtain ⟨v,hv⟩ := coverage _ (R.installed key)
  exact replay_honest_cost p key (R.policy p) (plan.range p) plan.hash R.cyclic
    (plan.raw p) (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p)
    v (R.setup key) hv

end Registration


end DeviceBinding.SharpDate.Honest.Online
