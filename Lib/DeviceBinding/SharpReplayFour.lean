-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayExact
import DeviceBinding.SharpReplayCapped

/-! A hard four-run cutoff is lossless here. The original, all verifier
words, optional siblings and counter retain their full joint law. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

namespace HonestRun
open Rewinding

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d)

local notation "A" => respond p d n hash cyclic w r
local notation "P" => threeCalls p d n hash cyclic w r
local notation "V" => setting p d n hash
local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "B" => simulateQ (cacheFirst (fun _ => none)) (augmented p d n hash P)

variable [DecidableEq Address]
local notation "T" => trial p d n hash (fun _ => none) P 3

theorem expected (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) :
    expRuns T = 4 := by
  have all : ∀ {z}, z ∈ support T → z.2 = 4 := fun hz => four p d n hash cyclic w r x ready hz
  rw [expRuns,tsum_eq_single 4]
  · have h : Pr{let v ← Prod.snd <$> T}[v = 4] = 1 := by
      rw [prEvent_map,prEvent_eq_one_iff]
      exact fun _ mem => all mem
    rw [h,mul_one,Nat.cast_ofNat]
  · intro j ne
    rw [prEvent_map]
    have h : Pr{let v ← T}[v.2 = j] = 0 := by
      rw [prEvent_eq_zero_iff]
      exact fun _ mem eq => ne (eq.symm.trans (all mem))
    rw [h,mul_zero]

theorem four_capped (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) :
    cappedTrial p d n hash (fun _ => none) P 3 3 =ᵈ T := by
  refine (capped_law p d n hash (fun _ => none) P 3 3).trans ?_
  refine EvalDistEq.of_forall_prEvent_eq fun e => ?_
  rw [prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun z hz => ?_
  have h : ¬ 3+1 < z.2 := by rw [four p d n hash cyclic w r x ready hz]; decide
  rw [FirstAccepting.RunLimit.keepOriginal,ite_eq_right h]

theorem capped_miss (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) :
    Pr{let z ← cappedTrial p d n hash (fun _ => none) P 3 3}[
      ¬ Found p d n hash z.1.1 z.1.2] = 1 - hitRate ∧ 1 - hitRate ≤ 3 * maximum := by
  rw [(four_capped p d n hash cyclic w r x ready).prEvent_eq]
  exact miss p d n hash cyclic w r x ready

end HonestRun
end DeviceBinding.SharpDate.Replay
