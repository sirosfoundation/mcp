-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyRow
import DeviceBinding.SharpPrivacyList

/-! The same one-row cache and public list work at every sampled issuer
and current nonce. The old nonce is fixed independently. Issuance uses
the two-input policy, and the current nonce is the full 32-octet draw. -/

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

noncomputable def nonce (_ : Parameters) : ProbComp PluginNonce :=
  Replay.nonce32 <$> ($ᵗ Replay.Nonce32)

def listing : Supplied.Listing := fun _ _ _ _ => [cell b hash m]

variable [DecidableEq Address]

local notation "A" => cell b hash m
local notation "T" => initial b hash m word
local notation "L" => listing b hash m
local notation "R" => PairTest.registration b

noncomputable def scope : Scope :=
  PairTest.common hash nonce (fun _ => T)

local notation "S" => scope b hash m word

theorem plans (p : Parameters) (hp : (R).Installed p) :
    good S R (PairTest.first b) p ∧ good S R (PairTest.second b) p :=
  PairTest.covered b hash nonce (fun _ => T) p hp

theorem listed (p : Parameters) (d : Request) (n : PluginNonce) :
    ∀ j, (T j).isSome → j ∈ L p d n T :=
  fun j h => List.mem_singleton.mpr ((single b hash m word j).mp h)

theorem one_limit (p : Parameters) : Sampled.limited S 1 p := by
  refine ⟨fun _ => {A},?_,fun _ _ => by simp⟩
  intro _ _
  apply covers_all
  exact fun j h => Finset.mem_singleton.mpr ((single b hash m word j).mp h)

theorem enum_all (index : Cover.Metadata) : Supplied.Enumerated index L S R 1 := by
  intro p _ n _
  refine ⟨fun j h _ => listed b hash m word p D n j h,?_⟩
  exact Cover.local_card index D n T [A]

/-- With no DATE metadata the unclassified prior row is always retained,
so the public word set contains precisely the one actual earlier reply. -/
theorem one_word (p : Parameters) (n : PluginNonce) :
    Supplied.replies (fun _ => none) L p D n T = {word} := by
  have keep : Cover.keep (fun _ => none) D n A = true := by
    rw [tagged]
    rfl
  change Cover.book T ([A].filter (Cover.keep (fun _ => none) D n)) = _
  simp [Cover.book,keep,present]

end Row

end DeviceBinding.SharpDate.Privacy
