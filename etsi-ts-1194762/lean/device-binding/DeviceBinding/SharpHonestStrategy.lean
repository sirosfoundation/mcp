-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestBranch
import DeviceBinding.SharpSampleLaw

/-! A strategy fixed before the public registration is sampled. The
holder asks once for raw 1 at its public point. The continuation sees
the public parameters, optional response and nonce, and uses the fixed
holder input and tape. A total fallback packet is required by the game
on refusal. No acceptance claim is made for that branch. -/

namespace DeviceBinding.SharpDate.Honest.Online.Branch
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (b : Fixture.Basis) (hash : Digest)
    (t : Tape Fixture.request) (fallback : Packet)
local notation "R" => Privacy.PairTest.registration b
local notation "D" => Fixture.request

def prover (params : Parameters) (reply : St) (n : Replay.Nonce32) : Replay.Prover :=
  match reply with
  | none => pure fallback
  | some σ => Replay.threeCalls ((R).forIssuer params.issuer) D
      (Replay.nonce32 n) hash (R).cyclic (wallet b σ) (draw t)

def strategy : Keyed.Sample.Strategy ℕ St Replay.Nonce32 :=
  ⟨ask b,fun _ => D,hash,fun _ => Replay.nonce32,prover b hash t fallback⟩

local notation "V" => strategy b hash t fallback

theorem budgets : Keyed.Sample.Budgets (R) (V) 0 3 1 := by
  refine ⟨fun _ _ => Replay.nonce_inj,fun p _ => (limits b p).1,?_,
    fun p _ => (limits b p).2⟩
  intro p _ st n
  cases st with
  | none => exact isQueryBoundP_pure _ _ 3
  | some σ =>
    exact Replay.three_budget ((R).forIssuer p.issuer) D
      (Replay.nonce32 n) hash (R).cyclic (wallet b σ) (draw t)

variable (k : BLSScalarˣ) (e : BLSScalar) (n : Replay.Nonce32)
local notation "P" => Registration.parameters (R) k
local notation "L" => Registration.policy (R) (P)
local notation "Q" => Replay.nonce32 n
local notation "Reader" => Keyed.Sample.Strategy.prover (V) (P)

theorem signed_program (σ : Signature) :
    Reader (some σ) n = Replay.threeCalls (P) D Q hash (R).cyclic (wallet b σ) (draw t) :=
  rfl

theorem refused_program : Reader none n = pure fallback := rfl

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

theorem key_support : k ∈ support keys := by
  unfold keys
  exact mem_support_uniformSample _

variable [DecidableEq Address] {a : Entry ℕ}
    (hit : issue ((Privacy.PairTest.registration b).parameters k) k
      ((Privacy.PairTest.registration b).policy ((Privacy.PairTest.registration b).parameters k))
      1 b.g e = some a)
include hit

theorem original_support (z : Replay.Decor)
    (mem : z ∈ support (Replay.original (P) D Q hash (fun _ => none)
      (Reader (some a.reply) n))) :
    (k,[a],n,z) ∈ support (Keyed.Sample.original (R) (V)) := by
  rw [Keyed.Sample.original,mem_support_bind_iff]
  refine ⟨k,key_support k,?_⟩
  rw [support_map]
  refine ⟨([a],n,z),?_,rfl⟩
  unfold Keyed.Sample.baseline Replay.prefixOriginal
  rw [mem_support_bind_iff]
  refine ⟨(some a.reply,(fun _ => none),[a]),supported b k e hit,?_⟩
  dsimp only
  rw [mem_support_bind_iff]
  refine ⟨n,mem_support_uniformSample _,?_⟩
  rw [support_map]
  exact ⟨z,mem,rfl⟩

theorem play_support (r : Replay.Saved) (count : ℕ)
    (mem : (r,count) ∈ support (Replay.trial (P) D Q hash (fun _ => none)
      (Reader (some a.reply) n) 3)) :
    ((k,[a],n,r),count) ∈ support (Keyed.Sample.play (R) (V) 3 none) := by
  rw [Keyed.Sample.play,mem_support_bind_iff]
  refine ⟨k,key_support k,?_⟩
  rw [support_map]
  refine ⟨(([a],n,r),count),?_,rfl⟩
  rw [Keyed.Sample.run]
  unfold Replay.prefixTrial
  rw [mem_support_bind_iff]
  refine ⟨(some a.reply,(fun _ => none),[a]),supported b k e hit,?_⟩
  dsimp only
  rw [mem_support_bind_iff]
  refine ⟨n,mem_support_uniformSample _,?_⟩
  rw [support_map]
  exact ⟨(r,count),mem,rfl⟩

end DeviceBinding.SharpDate.Honest.Online.Branch
