-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyRowNonceLive
import DeviceBinding.SharpPrivacyRowPrefixView

/-! The sharper nonce average through one actual public DATE read.
Both its word and the resulting table are retained, together with the
same sampled registration and live observation as in prefix_live. -/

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

variable (b : Fixture.Basis) (hash : Digest) (m : Replay.Nonce32)

local notation "P" => Fixture.sharp b
local notation "D" => Fixture.request
local notation "N" => Replay.nonce32 m
local notation "W" => Fixture.tag b

open Keyed

variable [DecidableEq Address]

local notation "A" => cell b hash m
local notation "R" => PairTest.registration b
local notation "I" => PairTest.first b
local notation "J" => PairTest.second b
local notation "K" => Supplied.Anchored.kernel (index b hash m) (listing b hash m)
local notation "UnitDraw" => (pure () : ProbComp Unit)
local notation "Reg" => (fun _ : Unit => PairTest.registration b)
local notation "U" => Profile.Prefix.scope (Warm.rules hash)
local notation "T" => initial b hash m

local notation "Before" => priorRead b hash m
variable (i : Inputs ℕ)
local notation "Real" => Profile.Prefix.realView UnitDraw Reg (Warm.rules hash) i Before

theorem nonce_prefix_live (which : i = I ∨ i = J) (t : ℕ) :
    tv (expose Timeout.includeReal <$> Real) (retainedAfter b hash m t) ≤ nonceFee t := by
  rw [live_view]
  refine prefix_bound b hash m Timeout.includeReal (readLive hash i)
    (fun σ r => Timeout.retained (U σ) r K (t+1)) (nonceFee t) (fun word => ?_)
  rw [readLive,Functor.map_map]
  exact nonce_live b hash m word i which t

end Row

end DeviceBinding.SharpDate.Privacy
