-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyRowPrefix

/-! One prefix, one current presentation. The live comparison is on
the actual retained verifier view. In the common-history comparison
both signing requests are real and only the presentation is simulated.
Both use the index for this particular prior DATE query. -/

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
local notation "Fee" => (fun t => Supplied.timeoutFee 1 (t+1) / blsOrder)

noncomputable def readLive (i : Inputs ℕ) (σ : Table) (r : Registration ℕ) :
    ProbComp Profile.Visible :=
  Live.verifier (U σ) r <$> r.sampled (r.replayHolder (plan (U σ) i))

noncomputable def retainedAfter (t : ℕ) : ProbComp (Kept Timeout.Retained) :=
  following b hash m (fun σ r => Timeout.retained (U σ) r K (t+1))

variable (i : Inputs ℕ)
local notation "Real" => Profile.Prefix.realView UnitDraw Reg (Warm.rules hash) i Before

theorem live_view :
    Real = following b hash m (readLive hash i) := by
  simp only [Profile.Prefix.realView,following,Profile.viewLaw,Profile.live,Sample.Setup.joint,
    readLive,pure_bind,Functor.map_map]
  rfl

theorem prefix_live (which : i = I ∨ i = J) (t : ℕ) :
    tv (expose Timeout.includeReal <$> Real) (retainedAfter b hash m t) ≤ Fee t := by
  rw [live_view]
  refine prefix_bound b hash m Timeout.includeReal (readLive hash i)
    (fun σ r => Timeout.retained (U σ) r K (t+1)) (Fee t) (fun word => ?_)
  rw [readLive,Functor.map_map]
  exact (anchored_live b hash m word i which t).1

theorem prefix_runs (which : i = I ∨ i = J) (t : ℕ) :
    tv ((fun z => expose Timeout.includeReal (z.1,Profile.observe (U z.1.2) z.2)) <$>
        Profile.Prefix.runs UnitDraw Reg (Warm.rules hash) i Before)
      (retainedAfter b hash m t) ≤ Fee t := by
  have E := prefix_live b hash m i which t
  rw [← Profile.Prefix.on_run,Functor.map_map] at E
  exact E

theorem prefix_common (side : Bool) (t : ℕ) :
    tv (expose Common.Capped.embed <$>
        Profile.Prefix.afterRead Before (fun σ => Sample.Setup.joint UnitDraw Reg
          (fun r => Common.sampled (U σ) r I J side)))
      (Profile.Prefix.afterRead Before (fun σ => Sample.Setup.joint UnitDraw Reg
        (fun r => Common.Capped.simulate (U σ) r I J K (t+1)))) ≤ Fee t :=
  prefix_bound b hash m Common.Capped.embed
    (fun σ r => Common.sampled (U σ) r I J side)
    (fun σ r => Common.Capped.simulate (U σ) r I J K (t+1)) (Fee t)
    (fun word => anchored_common b hash m word side t)

end Row

end DeviceBinding.SharpDate.Privacy
