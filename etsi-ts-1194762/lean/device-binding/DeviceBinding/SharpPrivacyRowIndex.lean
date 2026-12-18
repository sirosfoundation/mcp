-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyRowScope
import DeviceBinding.SharpPrivacyAnchoredCostLive

/-! A public partial index for the one-row example. The lookup takes
the stored DATE bytes and the corresponding public statement. For
this prior the committed point is known at every occupied in-scope
address. Other byte strings receive no classification. -/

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

/-- Only the public request, statement and earlier query bytes are
required. There is no opening, secret or current credential input. -/
def singletonIndex (d : Request) (s : DateRangePortStatement)
    (payload : ByteArray) : Cover.Prepared.Metadata :=
  fun a => if a = payload then some (d,s) else none

theorem singleton_here (d : Request) (s : DateRangePortStatement) (payload : ByteArray) :
    singletonIndex d s payload payload = some (d,s) := by
  simp [singletonIndex]

def oldStatement : DateRangePortStatement :=
  ⟨Fixture.common b,hash P D N (Fixture.common b),N⟩

def oldBytes : ByteArray :=
  dateKey D (Fixture.gens b) (oldStatement b hash m) b.cyclic (1,1) 0

def index : Cover.Prepared.Metadata :=
  singletonIndex D (oldStatement b hash m) (oldBytes b hash m)

local notation "A" => cell b hash m
local notation "M" => index b hash m

theorem encoded : A = Address.date (oldBytes b hash m) := tagged b hash m

theorem sound : Cover.Prepared.Sound M := by
  intro a d s h
  unfold index singletonIndex at h
  split at h
  next eq =>
    cases h
    exact ⟨_,eq⟩
  next => cases h

theorem indexed :
    M (oldBytes b hash m) = some (D,oldStatement b hash m) :=
  singleton_here D (oldStatement b hash m) (oldBytes b hash m)

theorem point : Cover.Prepared.point M A = some (Fixture.common b) := by
  rw [encoded,Cover.Prepared.point,indexed]
  rfl

variable [DecidableEq Address]

local notation "T" => initial b hash m word
local notation "L" => listing b hash m
local notation "R" => PairTest.registration b
local notation "S" => scope b hash m word

theorem known (n : PluginNonce) : Cover.Prepared.Known M D n T [A] := by
  intro j hj
  have E := (single b hash m word j).mp (List.mem_filter.mp hj).2
  rw [E,point]
  rfl

theorem prepared : Supplied.Anchored.Prepared M L S R 1 := by
  intro p _ n _
  exact ⟨listed b hash m word p D n,known b hash m word n,le_rfl⟩

end Row

end DeviceBinding.SharpDate.Privacy
