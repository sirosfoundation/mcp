-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayRowLaw

/-! Exact unconditional compatibility probability and complete-run
counter for the actual empty-table three-call honest replay. -/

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

noncomputable def hitRate : ℝ≥0∞ :=
  ∑ c : Row, (Fintype.card Row : ℝ≥0∞)⁻¹ * rate c


variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d)

local notation "A" => respond p d n hash cyclic w r
local notation "P" => threeCalls p d n hash cyclic w r
local notation "V" => setting p d n hash
local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "B" => simulateQ (cacheFirst (fun _ => none)) (augmented p d n hash P)

local notation "F" => table p d n hash cyclic w r
local notation "idx" => fun (i : Fin 3) (z : Run) => RunOut.idx z i

local notation "cmp" => fun (i : Fin 3) => PairSlot.compat (slots i)
local notation "run" => runAt p d n hash cyclic w r
local notation "passed" => eligible F (idx) (cmp)
local notation "R" => full p d n hash (fun _ => none) P 3
local notation "T" => trial p d n hash (fun _ => none) P 3
local notation "finish" => result p d n hash cyclic w r

variable [DecidableEq Address]
local notation "found" => fun (z : Candidate) => Found p d n hash (Prod.fst (Prod.fst z)) (Prod.snd (Prod.fst z))

theorem four (x : BLSScalar) (ready : Eligible p d w r.t r.rho x)
    {z} (hz : z ∈ support T) : z.2 = 4 := by
  rw [support_eq_of_evalDistEq (trial_rows p d n hash cyclic w r x ready),
      mem_support_bind_iff] at hz
  obtain ⟨c,_,hy⟩ := hz
  rw [support_map] at hy
  obtain ⟨y,h,rfl⟩ := hy
  exact (row_price p d n hash cyclic w r x ready c).1 y h

private theorem found_iff {z} (hz : z ∈ support T) :
    found z ↔ z.1.2.isSome = true := by
  constructor
  · rintro ⟨s,h,_⟩
    rw [h]
    rfl
  · intro h
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp h
    exact ⟨s,hs,supported p d n hash _ P 3 hz hs⟩

theorem hits (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) :
    Pr{let z ← T}[found z] = hitRate := by
  have law := trial_rows p d n hash cyclic w r x ready
  rw [prEvent_congr_of_support _ _ _ (fun z hz => found_iff p d n hash cyclic w r hz),
    law.prEvent_eq,prEvent_bind_eq_sum_fintype,hitRate]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton,prEvent_map]
  apply congrArg ((Fintype.card Row : ℝ≥0∞)⁻¹ * ·)
  rw [← (row_price p d n hash cyclic w r x ready c).2.1]
  exact prEvent_congr_of_support _ _ _ (fun z _ => picked p d n hash cyclic w r c z)

theorem miss (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) :
    Pr{let z ← T}[¬ found z] = 1 - hitRate ∧ 1 - hitRate ≤ 3 * maximum := by
  rw [prEvent_not_eq_one_sub,hits p d n hash cyclic w r x ready]
  refine ⟨rfl,?_⟩
  rw [← hits p d n hash cyclic w r x ready,
    prEvent_congr_of_support _ _ _ (fun z hz => found_iff p d n hash cyclic w r hz),
    ← prEvent_not_eq_one_sub,(trial_rows p d n hash cyclic w r x ready).prEvent_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun c => ?_
  rw [prEvent_map]
  refine le_trans (le_of_eq ?_) (row_price p d n hash cyclic w r x ready c).2.2
  exact prEvent_congr_of_support _ _ _ (fun z _ => not_congr (picked p d n hash cyclic w r c z))

end HonestRun
end DeviceBinding.SharpDate.Replay
