-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpLiveEvent

/-! Price recovery loss solely on the mass of successful attempts,
without drawing another tape or conditioning on an observed acceptance. -/

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest OracleComp OracleSpec ENNReal
variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)

variable [DecidableEq Address] (ε : ℝ≥0∞)
local notation "S" => scored p d hash cyclic x policy m pk h nonce start
local notation "Pass" => Passes p d hash x policy m pk
local notation "Ret" => Returned p d hash x policy h

variable (a : Entry Raw) (n : PluginNonce) (r : Draw d)
local notation "W" => credential h a.input a.reply
local notation "C" => capture p d n hash cyclic W r start
local notation "Z" => annotate d a n r

theorem passes_iff (log : Logged p x policy m pk a)
    (ready : Ready p d W x) {u} (hu : u ∈ support C) :
    Pass (Z u) ↔ keep p W r.t r.rho = true := by
  have law := capture_original p d n hash cyclic W r start
  have mem : u.1 ∈ support (readPacket p d n hash cyclic W start r) := by
    rw [← support_eq_of_evalDistEq law,support_map]
    exact ⟨u,hu,rfl⟩
  have eq := succeeds_iff p d n hash cyclic W x r start ready mem
  refine ⟨?_,fun go => recorded_success p d hash x policy m pk a n u.1 log (eq.mpr go)⟩
  rintro ⟨_,k,_,_,hk,yes,_⟩
  have en : n = k := Option.some.inj hk
  subst k
  exact eq.mp yes

theorem capture_price (price : PairPrice p d hash cyclic x start ε)
    (log : Logged p x policy m pk a) (input : a.input = subject p W)
    (ready : Ready p d W x) :
    Pr{let z ← (Z) <$> C}[Pass z ∧ ¬ Ret z] ≤ Pr{let z ← (Z) <$> C}[Pass z] * ε := by
  rw [prEvent_map,prEvent_map]
  have ok := fun u (hu : u ∈ support C) =>
    passes_iff p d hash cyclic x policy m pk h start a n r log ready hu
  by_cases go : keep p W r.t r.rho = true
  · rw [prEvent_eq_one_of_forall_mem_support _ _ (fun u hu => (ok u hu).mpr go),one_mul]
    have yes := eligible p d W x r ready go
    obtain ⟨logged,mem⟩ := single_row p W x policy log input
    rw [capture,ite_eq_left go,prEvent_map]
    refine le_trans (prEvent_mono_of_support _ _ _ ?_) (price n W r yes)
    intro z hz bad pairs
    have result := honest_delivered p d n hash cyclic W r x start yes policy [a] logged mem hz pairs
    exact bad.2 ⟨a,n,r,z.1,rfl,rfl,rfl,rfl,
      (save_reads p d n hash cyclic W r start go hz).2,result⟩
  · have zero : Pr{let u ← C}[Pass (Z u) ∧ ¬ Ret (Z u)] = 0 :=
      (prEvent_eq_zero_iff _ _).mpr fun u hu yes => go ((ok u hu).mp yes.1)
    rw [zero]
    exact bot_le

end DeviceBinding.SharpDate.Keyed.Live
