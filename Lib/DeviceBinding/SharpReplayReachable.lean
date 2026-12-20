-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayRational

/-! Positive support on an eligible fixed tape, starting at the actual
three-read prover. The original accepts on any table. The existence of
a joint sibling return below is for an empty initial table only. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d) [DecidableEq Address] (initial : Table)
    (x : BLSScalar) (ready : Eligible p d w r.t r.rho x)

local notation "P" => threeCalls p d n hash cyclic w r
local notation "T" => trial p d n hash (fun _ => none) P 3
local notation "O" => original p d n hash initial P

include ready

theorem original_pass {z : Decor} (hz : z ∈ support O) :
    Accepted p d n hash x z ∧ z.1 = respond p d n hash cyclic w r z.2 := by
  rw [three_law,mem_support_bind_iff] at hz
  obtain ⟨a,_,h⟩ := hz
  rw [support_pure,Set.mem_singleton_iff] at h
  subst z
  exact ⟨respond_accepted p d n hash cyclic w r x ready a.1,rfl⟩

theorem original_reached :
    ∃ z ∈ support O, Accepted p d n hash x z := by
  obtain ⟨z,hz⟩ := support_nonempty O
  exact ⟨z,hz,(original_pass p d n hash cyclic w r initial x ready hz).1⟩

theorem replay_reached :
    ∃ z ∈ support T, Accepted p d n hash x z.1.1 ∧ Found p d n hash z.1.1 z.1.2 ∧ z.2 = 4 := by
  have pos := lt_of_lt_of_eq HonestRun.hitRate_pos
    (HonestRun.hits p d n hash cyclic w r x ready).symm
  obtain ⟨z,hz,found⟩ := (prEvent_pos_iff _ _).mp pos
  exact ⟨z,hz,three_pass p d n hash cyclic w r _ x ready z hz,found,
    HonestRun.four p d n hash cyclic w r x ready hz⟩

/-- The selected successful return and the scored original can be
witnessed simultaneously. Both retain all three raw oracle words. -/
theorem joint_reached :
    ∃ (z : Decor) (s : Siblings), ((z,some s),4) ∈ support T ∧
      z ∈ support (original p d n hash (fun _ => none) P) ∧
      Accepted p d n hash x z ∧ Native p d n hash z.1 s := by
  obtain ⟨⟨⟨z,sib⟩,runs⟩,hz,ok,⟨s,hs,native⟩,count⟩ :=
    replay_reached p d n hash cyclic w r x ready
  change sib = some s at hs
  change runs = 4 at count
  subst sib runs
  refine ⟨z,s,hz,?_,ok,native⟩
  have E := original_law p d n hash (fun _ => none) P 3 (three_budget p d n hash cyclic w r)
  rw [← support_eq_of_evalDistEq E,support_map]
  exact ⟨_,hz,rfl⟩

end DeviceBinding.SharpDate.Replay
