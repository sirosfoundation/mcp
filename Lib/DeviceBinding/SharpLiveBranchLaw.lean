-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpLiveContact

/-! Exact partition of the replay probability on an attempted honest
wallet tape. Occupancy forces failure of this fixed-tape replay even
though the wallet continues to use the old reply. -/

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
open Honest OracleComp OracleSpec ENNReal
open Honest.Online
variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)


variable (a : Entry Raw) (n : PluginNonce) (r : Draw d)
local notation "W" => credential h a.input a.reply
local notation "Q" => queries p d n hash cyclic W r
local notation "Occupied" => Privacy.Occupied start Q
local notation "C" => capture p d n hash cyclic W r start
local notation "Z" => annotate d a n r
local notation "P" => Replay.threeCalls p d n hash cyclic W r
local notation "T" => Replay.trial p d n hash start P 3
local notation "Pass" => Passes p d hash x policy m pk
local notation "Exact" => Matches p d hash x policy h

variable [DecidableEq Address]
local notation "Hot" => Contact p d hash x start
local notation "rate" => Replay.HonestRun.hitRate

theorem successful_branch (log : Logged p x policy m pk a)
    (input : a.input = subject p W) (ready : Ready p d W x)
    (go : keep p W r.t r.rho = true) :
    Pr{let z ← (Z) <$> C}[Pass z ∧ Exact z.1] =
      Pr{let z ← T}[Replay.Found p d n hash z.1.1 z.1.2] := by
  rw [prEvent_map]
  refine Eq.trans (prEvent_congr_of_support _ _
    (fun u => Exact (Z u).1) (fun u hu => and_iff_right
      ((passes_iff p d hash cyclic x policy m pk h start a n r log ready hu).mpr go))) ?_
  rw [capture,ite_eq_left go,prEvent_map]
  exact prEvent_congr_of_support _ _ _
    (fun _ hu => saved_match p d hash cyclic x policy m pk h start a n r
      (eligible p d W x r ready go) log input hu go)

theorem exact_branch (log : Logged p x policy m pk a)
    (input : a.input = subject p W) (ready : Ready p d W x) :
    Pr{let z ← (Z) <$> C}[Pass z ∧ Exact z.1] =
      Pr{let z ← (Z) <$> C}[Pass z ∧ ¬ Hot z.1.1] * rate := by
  have ok := fun u (hu : u ∈ support C) =>
    passes_iff p d hash cyclic x policy m pk h start a n r log ready hu
  by_cases go : keep p W r.t r.rho = true
  · rw [successful_branch p d hash cyclic x policy m pk h start a n r log input ready go,
      prEvent_map]
    have always := fun u (hu : u ∈ support C) =>
      contact_on p d hash cyclic x h start a n r go hu
    by_cases occ : Occupied
    · obtain ⟨i,hit⟩ := occ
      have neq := Option.isSome_iff_ne_none.mp hit
      have miss := occupied_miss p d n hash cyclic W r start i neq
      have none := (prEvent_eq_one_iff _ _).mp miss
      rw [(prEvent_eq_zero_iff _ _).mpr none,
        (prEvent_eq_zero_iff _ _).mpr (fun u hu pass => pass.2 ((always u hu).mpr ⟨i,hit⟩)),
        zero_mul]
    · have fresh : ∀ i, start (Q i) = none := by
        intro i
        by_contra hit
        exact occ ⟨i,Option.isSome_iff_ne_none.mpr hit⟩
      rw [prEvent_eq_one_of_forall_mem_support C (fun u => Pass (Z u) ∧ ¬ Hot (Z u).1.1) (fun u hu =>
            ⟨(ok u hu).mpr go,mt (always u hu).mp occ⟩),one_mul,
          trial_fresh p d n hash cyclic W r start fresh]
      exact Replay.HonestRun.hits p d n hash cyclic W r x (eligible p d W x r ready go)
  · rw [prEvent_map,prEvent_map]
    have stop : ∀ u ∈ support C, ¬Pass (Z u) := fun u hu => mt (ok u hu).mp go
    rw [(prEvent_eq_zero_iff _ _).mpr (fun u hu pass => stop u hu pass.1),
      (prEvent_eq_zero_iff _ _).mpr (fun u hu pass => stop u hu pass.1),zero_mul]

end DeviceBinding.SharpDate.Keyed.Live
