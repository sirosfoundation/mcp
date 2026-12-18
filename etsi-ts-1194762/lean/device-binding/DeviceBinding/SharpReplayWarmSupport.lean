-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestWarmSample
import DeviceBinding.SharpHonestReachable
import DeviceBinding.SharpHonestOccupied

/-! The warmed prefix really chooses this earlier DATE reply and
successful signing entry. Project the saved trial to its own scored
original without replacing the cache, even on a missed sibling. -/

namespace DeviceBinding.SharpDate.Honest.Online.Warm
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable (b : Fixture.Basis) (hash : Digest) (m : Replay.Nonce32)
    (t : Tape Fixture.request) (fallback : Packet)
local notation "R" => Privacy.PairTest.registration b
local notation "D" => Fixture.request
local notation "V" => strategy b hash m t fallback
variable (k : BLSScalarˣ) (e : BLSScalar) (n : Replay.Nonce32) [DecidableEq Address]
local notation "P" => Registration.parameters (R) k
local notation "L" => Registration.policy (R) (P)
local notation "Q" => Replay.nonce32 n
local notation "Orig" => Keyed.Sample.original (R) (V)
local notation "Game" => Keyed.Sample.play (R) (V) 3 none
variable (word : FieldWord)
local notation "T" => Privacy.Row.initial b hash m word
local notation "C" => ask b hash m


omit [DecidableEq Address] in
private theorem identifies {p q : Parameters} {c v : BlsG1} {a : Address}
    (d : Request) (x y : PluginNonce)
    (now : Privacy.Names p d x hash c a) (old : Privacy.Names q d y hash v a) :
    x = y := by
  cases a with
  | holder | validity => exact now.2.2.1.symm.trans old.2.2.1
  | date =>
    obtain ⟨_,u⟩ := now
    obtain ⟨_,v⟩ := old
    exact congrArg DateRangePortStatement.nonce (d.payload_inj (u.trans v.symm)).1

/-- The nonce is carried by every actual query. This disjointness
also holds across different sampled issuer parameters. -/
theorem clear (ne : n ≠ m) (w : Credential) (i : Fin 3) :
    T (queries (P) D Q hash (R).cyclic w (Branch.draw t) i) = none := by
  by_contra clash
  have eq := (Privacy.Row.single b hash m word _).mp (Option.isSome_iff_ne_none.mpr clash)
  have now := Privacy.names_query (P) D Q hash (R).cyclic w (Branch.draw t) i
  have old := Privacy.names_query (Fixture.sharp b) D (Replay.nonce32 m) hash b.cyclic
    (Fixture.tag b) Privacy.Row.draw 2
  rw [eq] at now
  exact ne (Replay.nonce_inj (identifies hash D Q _ now old))

variable {a : Entry ℕ}
    (hit : issue ((Privacy.PairTest.registration b).parameters k) k
      ((Privacy.PairTest.registration b).policy ((Privacy.PairTest.registration b).parameters k))
      1 b.g e = some a)
include hit

theorem supported : (some a.reply,T,[a]) ∈ support (start (P) k (L) C) := by
  rw [start_law,mem_support_bind_iff]
  refine ⟨word,mem_support_uniformSample _,?_⟩
  rw [mem_support_bind_iff]
  exact ⟨e,mem_support_uniformSample _,by simp [hit]⟩

local notation "B" => Replay.threeCalls (P) D Q hash (Registration.cyclic R)
  (Branch.wallet b (Entry.reply a)) (Branch.draw t)

theorem reached_both (r : Replay.Saved) (count : ℕ)
    (mem : (r,count) ∈ support (Replay.trial (P) D Q hash T B 3)) :
    (k,[a],n,r.1) ∈ support Orig ∧ ((k,[a],n,r),count) ∈ support Game := by
  have begin := supported b hash m k e word hit
  constructor
  · have law := Replay.original_law (P) D Q hash T B 3
      (Replay.three_budget (P) D Q hash (R).cyclic (Branch.wallet b a.reply) (Branch.draw t))
    have orig : r.1 ∈ support (Replay.original (P) D Q hash T B) := by
      rw [← support_eq_of_evalDistEq law,support_map]
      exact ⟨_,mem,rfl⟩
    rw [Keyed.Sample.original,mem_support_bind_iff]
    refine ⟨k,Branch.key_support k,?_⟩
    rw [support_map]
    refine ⟨([a],n,r.1),?_,rfl⟩
    unfold Keyed.Sample.baseline Replay.prefixOriginal
    rw [mem_support_bind_iff]
    refine ⟨(some a.reply,T,[a]),begin,?_⟩
    dsimp only
    rw [mem_support_bind_iff]
    refine ⟨n,mem_support_uniformSample _,?_⟩
    rw [support_map]
    exact ⟨r.1,orig,rfl⟩
  · rw [Keyed.Sample.play,mem_support_bind_iff]
    refine ⟨k,Branch.key_support k,?_⟩
    rw [support_map]
    refine ⟨(([a],n,r),count),?_,rfl⟩
    rw [Keyed.Sample.run]
    unfold Replay.prefixTrial
    rw [mem_support_bind_iff]
    refine ⟨(some a.reply,T,[a]),begin,?_⟩
    dsimp only
    rw [mem_support_bind_iff]
    refine ⟨n,mem_support_uniformSample _,?_⟩
    rw [support_map]
    exact ⟨(r,count),mem,rfl⟩

end DeviceBinding.SharpDate.Honest.Online.Warm
