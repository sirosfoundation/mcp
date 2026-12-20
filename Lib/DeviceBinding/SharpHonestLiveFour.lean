-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestReplayCost
import DeviceBinding.SharpReplayFour

/-! Exact number of complete runs for the live one-request holder
with a fresh cache. Issuer refusal and the pre-read guard cost zero.
A release costs four even when compatible extraction fails. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal

theorem average_four {A : Type} (X : ProbComp A) (count : A → ℕ)
    (event : A → Prop)
    (law : ∀ z ∈ support X, (event z → count z = 4) ∧ (¬ event z → count z = 0)) :
    completeRuns X count = 4 * Pr{let z ← X}[event z] := by
  rw [completeRuns,expRuns,tsum_eq_single 4]
  · rw [prEvent_map,prEvent_map,Nat.cast_ofNat]
    apply congrArg ((4 : ℝ≥0∞) * ·)
    refine prEvent_congr_of_support _ _ _ (fun z hz => ?_)
    exact ⟨fun eq => by
      by_contra no
      exact (by decide : (4 : ℕ) ≠ 0) (eq.symm.trans ((law z hz).2 no)),(law z hz).1⟩
  · intro j ne
    by_cases zero : j = 0
    · simp [zero]
    rw [prEvent_map,prEvent_map]
    have no : Pr{let z ← X}[count z = j] = 0 := by
      rw [prEvent_eq_zero_iff]
      intro z hz eq
      by_cases yes : event z
      · exact ne (eq.symm.trans ((law z hz).1 yes))
      · exact zero (eq.symm.trans ((law z hz).2 yes))
    rw [no,mul_zero]

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) [DecidableEq Address] (start : Table)
    (v : BLSScalar) (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (fresh : start = fun _ => none)

include setup ok fresh

theorem scored_four {z : Scored Raw d}
    (hz : z ∈ support (scored p d hash cyclic x policy m pk h nonce start)) :
    (z.1.2.1 ≠ none → z.1.2.2 = 4) ∧ (¬ z.1.2.1 ≠ none → z.1.2.2 = 0) := by
  obtain ⟨e,⟨_,rfl⟩ | ⟨a,n,r,u,hi,_,_,hu,rfl⟩⟩ :=
    scored_support p d hash cyclic x policy m pk h nonce start hz
  · simp
  let w := credential h a.input a.reply
  have ready := (ready_of_issue p d x policy m pk h v setup ok e hi).2
  change (u.2.1 ≠ none → u.2.2 = 4) ∧ (¬ u.2.1 ≠ none → u.2.2 = 0)
  rw [capture] at hu
  split at hu
  · rename_i go
    rw [support_map] at hu
    obtain ⟨y,hy,rfl⟩ := hu
    rw [fresh] at hy
    have four := Replay.HonestRun.four p d n hash cyclic w r x (eligible p d w x r ready go) hy
    exact ⟨fun _ => four,by simp [save]⟩
  · rw [support_pure,Set.mem_singleton_iff] at hu
    subst u
    simp

namespace Online

theorem replay_four {z}
    (hz : z ∈ support (challenge p x policy
      (replayClient p policy d hash cyclic m pk h nonce start))) :
    (released z ↔ Success p d hash x policy m pk (attachReplay z).1) ∧
    (released z → counter z = 4) ∧ (¬ released z → counter z = 0) := by
  have hsup : attachReplay z ∈ support
      (monitored p d hash cyclic x policy m pk h nonce start) := by
    rw [← replay_law,support_map]
    exact ⟨z,hz,rfl⟩
  rw [monitored,support_map] at hsup
  obtain ⟨y,hy,eq⟩ := hsup
  unfold released counter
  rw [← eq]
  exact ⟨release_success p d hash cyclic x policy m pk h nonce start v setup ok hy,
    scored_four p d hash cyclic x policy m pk h nonce start v setup ok fresh hy⟩

omit setup ok fresh

namespace Registration

variable (R : Registration Raw) (plan : Plan Raw)
    (coverage : ∀ params, R.Installed params → R.Covered plan params)
    (empty : ∀ params, R.Installed params → plan.prior params = fun _ => none)

include coverage empty

local notation "M" => R.sampled (R.replayHolder plan)

theorem sampled_four {z} (hz : z ∈ support M) :
    let q := R.parameters z.1
    (released z.2 ↔ Success q (plan.range q) plan.hash z.1 (R.policy q)
      (plan.raw q) (plan.point q) (attachReplay z.2).1) ∧
    (released z.2 → counter z.2 = 4) ∧ (¬ released z.2 → counter z.2 = 0) := by
  rw [sampled,mem_support_bind_iff] at hz
  obtain ⟨key,_,step⟩ := hz
  rw [support_map] at step
  obtain ⟨y,hy,rfl⟩ := step
  let q := R.parameters key
  obtain ⟨a,ha⟩ := coverage _ (R.installed key)
  exact replay_four q (plan.range q) plan.hash R.cyclic key (R.policy q)
    (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)
    a (R.setup key) ha (empty _ (R.installed key)) hy

theorem sampled_four_exact :
    completeRuns M (fun z => counter z.2) = 4 * (1 - fee) ^ 3 := by
  rw [average_four M _ (fun z => released z.2)
    (fun z hz => (R.sampled_four plan coverage empty hz).2),
    ← R.sampled_replay_exact plan coverage]
  apply congrArg ((4 : ℝ≥0∞) * ·)
  exact prEvent_congr_of_support _ _ _
    (fun z hz => (R.sampled_four plan coverage empty hz).1)

end Registration

end Online


end DeviceBinding.SharpDate.Honest
