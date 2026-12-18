-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestWithin
import DeviceBinding.SharpHonestPivot

/-! Any fixed wallet tape at any prior. Prior hits change the ordering
of positions. The two scans through cacheFirst and the final verifier
scan together can still only create three positional entries. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal Socket.Credential Rewinding

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d) (start : Honest.Table)

local notation "A" => respond p d n hash cyclic w r
local notation "P" => threeCalls p d n hash cyclic w r
local notation "V" => setting p d n hash
local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "B" => simulateQ (cacheFirst start) (augmented p d n hash P)

theorem prior_scans :
    proveVerify V B =
      (do let a ← part Q start
          let b ← part Q start
          let c ← scan Q
          pure ((A a,b),c)) := by
  simp only [proveVerify,liftProver,augmented,Decoration.append,threeCalls,
    simulateQ_bind,simulateQ_pure,bind_assoc,pure_bind,part]
  refine bind_congr fun a => ?_
  rw [respond_key]
  refine bind_congr fun b => ?_
  have hi : ∀ i, (V).hashOf i (A a,b) = Q i := fun i =>
    (hash_key p d n hash _ _ i).trans (congrFun (respond_key p d n hash cyclic w r a) i)
  exact congrArg (fun x => do let c ← scan x; pure ((A a,b),c)) (funext hi)

variable [DecidableEq Address]

theorem active (c : Row) (z : RunOut 3 6 Decor)
    (hz : z ∈ support (posRun V B 6 c)) (i : Fin 3) (j : Fin 9)
    (hi : z.idx i = some j) : j.val < 3 := by
  rw [posRun_eq,prior_scans,support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  have within : Within Q y.2 := by
    rw [← collect_scan] at hy
    simp only [simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,
      mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hy
    obtain ⟨a,ha,b,hb,u,hu,rfl⟩ := hy
    have begin : Within Q ((∅,[]),0) := by simp [Within]
    exact within_part Q (fun _ => none) c
      (within_part Q start c (within_part Q start c begin ha) hb) hu
  have he : posIdx y.2.1.2 ((V).hashOf i y.1.1) = some j := hi
  obtain ⟨hj,_⟩ := posIdx_eq_some he
  exact hj.trans_le (Within.length Q within)

/-- Expected complete replay runs, including the original. No hard
cutoff asserted on previously occupied addresses. -/
theorem prior_cost :
    expRuns (trial p d n hash start P 3) ≤ 4 := by
  have X := Pivot.limited (V) slots 6 B (mult p d n hash)
    (fun j => decide (j.val < 3))
    (fun c z hz i j hi => decide_eq_true (active p d n hash cyclic w r start c z hz i j hi))
  rw [← Trace.forget_law, expRuns_eq_expectedCalls] at X
  have h := Rewinding.expectedCalls_map_output Prod.snd (full p d n hash start P 3)
  rw [expRuns_eq_expectedCalls,trial,Rewinding.expectedCalls_map_output]
  unfold full at h
  rw [h] at X
  refine X.trans (le_of_eq ?_)
  norm_num [Fin.sum_univ_succ]

end DeviceBinding.SharpDate.Replay.HonestRun
