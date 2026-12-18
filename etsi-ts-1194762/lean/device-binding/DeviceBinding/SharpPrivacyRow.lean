-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyPair
import DeviceBinding.SharpReplayNonce

/-! A single prior DATE read for the two-input fixture with range [0,3].
The old request uses a fixed earlier nonce and the public parameters
at issuer one. The later issuer and nonce are sampled separately. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

open Sampled Honest.Online
namespace Row

variable (b : Fixture.Basis) (hash : Digest) (m : Replay.Nonce32) (word : FieldWord)

local notation "P" => Fixture.sharp b
local notation "D" => Fixture.request
local notation "N" => Replay.nonce32 m
local notation "W" => Fixture.tag b

def draw : Honest.Draw D := ⟨Fixture.draws,1,0⟩

/-- The prior address is a genuine DATE query of the fixture. The
entire table is fixed independently of the later client and issuer. -/
def cell : Address :=
  Honest.queries P D N hash b.cyclic W draw 2

local notation "A" => cell b hash m

theorem tagged :
    A = Address.date (dateKey D (Fixture.gens b)
      ⟨Fixture.common b,hash P D N (Fixture.common b),N⟩ b.cyclic (1,1) 0) := rfl

theorem read_key (a c : FieldWord) :
    Replay.key P D N hash (Honest.answer P D N hash b.cyclic W draw a c word) 2 = A :=
  congrFun (keys_answer P D N hash b.cyclic W draw a c word) 2

variable [DecidableEq Address]

def initial : Table := fun j => if j = A then some word else none

local notation "T" => initial b hash m word

theorem present : T A = some word := by simp [initial]

theorem single (j : Address) : (T j).isSome ↔ j = A := by
  by_cases h : j = A <;> simp [initial,h]

theorem size : CacheSize T 1 :=
  ⟨[A],le_rfl,fun j h => List.mem_singleton.mpr ((single b hash m word j).mp h)⟩

/-- An empty logical cache and one earlier lookup can produce this
particular prior and supplied reply. -/
theorem reachable : (word,T) ∈ support ((roStep A).run (fun _ => none)) := by
  rw [PSDate.Config.fresh_step _ _ rfl,mem_support_bind_iff]
  refine ⟨word,mem_support_uniformSample _,?_⟩
  rw [support_pure,Set.mem_singleton_iff]
  refine Prod.ext rfl ?_
  change T = Function.update (fun _ => none) A (some word)
  funext j
  by_cases h : j = A
  · rw [h,present,Function.update_self]
  · rw [Function.update_of_ne h]
    exact ite_eq_right h

theorem reread : (roStep A).run T = pure (word,T) := by
  simp [roStep,StateT.run_bind,StateT.run_get,present]

/-- At the original key, this is the exact probability of a nonce
admitting some packet with an old query. It does not measure a hit
by a random honest packet. -/
theorem occupied_nonce :
    Pr{let n ← $ᵗ Replay.Nonce32}[Replay.Occupied P D hash T (Replay.nonce32 n)] =
      (1 : ℝ≥0∞) / 2^256 := by
  have E := Replay.one_occupied P D hash m (Honest.answer P D N hash b.cyclic W draw 0 0 word) 2 word
  rw [read_key] at E
  exact E

end Row

end DeviceBinding.SharpDate.Privacy
