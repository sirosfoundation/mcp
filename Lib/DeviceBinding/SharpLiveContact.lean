-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpLiveReport
import DeviceBinding.SharpHonestOccupied
import DeviceBinding.SharpPrivacyExact
import DeviceBinding.SharpReplayCube

/-! A prior cell matters to replay exactly when it occurs among the three
actual addresses on a released presentation. Use the same public contact
test as the designated-verifier privacy analysis. -/

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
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

def Contact (z : Trial Raw) : Prop :=
  Privacy.Exact.contact p d hash start (Privacy.view p d hash x z)

variable [DecidableEq Address]

theorem contact_on (go : keep p W r.t r.rho = true) {u} (hu : u ∈ support C) :
    Contact p d hash x start (Z u).1.1 ↔ Occupied := by
  have law := capture_original p d n hash cyclic W r start
  have mem : u.1 ∈ support (readPacket p d n hash cyclic W start r) := by
    rw [← support_eq_of_evalDistEq law,support_map]
    exact ⟨u,hu,rfl⟩
  have act := (read_support p d n hash cyclic W r start mem).2.2
  rw [ite_eq_left go] at act
  let H := total u.1.2
  have out := act.2 H (total_extends u.1.2)
  change (match some n, u.1.1 with
    | some k,some o => Privacy.Occupied start (readQueries p d k hash o)
    | _,_ => False) ↔ _
  rw [out]
  exact iff_of_eq (congrArg (Privacy.Occupied start) (replay p d n hash cyclic W r H))

theorem saved_match (yes : Eligible p d W r.t r.rho x)
    (log : Logged p x policy m pk a) (input : a.input = subject p W)
    {u} (hu : u ∈ support T) (go : keep p W r.t r.rho = true) :
    Exact ((Z (save p d n hash start u)).1) ↔
      Replay.Found p d n hash u.1.1 u.1.2 := by
  constructor
  · rintro ⟨_,k,saved,_,_,nk,out,_,del,_⟩
    have nn : n = k := Option.some.inj nk
    subst k
    have eq : u.1 = saved := Option.some.inj out
    rw [eq]
    obtain ⟨s,_,_,_,got,pair,_⟩ := del
    exact ⟨s,got,pair⟩
  · intro pairs
    obtain ⟨hist,mem⟩ := single_row p W x policy log input
    have exact := honest_delivered p d n hash cyclic W r x start yes policy [a] hist mem hu pairs
    exact erased p d hash x policy h _ ⟨a,n,r,u.1,rfl,rfl,rfl,rfl,
      (save_reads p d n hash cyclic W r start go hu).2,exact⟩

end DeviceBinding.SharpDate.Keyed.Live
