-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyRowCost
import DeviceBinding.SharpProfilePrefixView
import DeviceBinding.SharpHonestWarmSample

/-! Average over the actual earlier tagged lookup. Preserve both the
reply and the entire initial cache on every outcome. The prior table
and public registration accompany the respective real or simulated
observations, including an outer timeout. -/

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

noncomputable def priorRead : ProbComp (FieldWord × Table) :=
  (roStep A).run (fun _ => none)

local notation "Before" => priorRead b hash m

theorem support_prior {z} (h : z ∈ support Before) :
    z.2 = T z.1 ∧ z.2 A = some z.1 ∧ CacheSize z.2 1 ∧ ¬ CacheSize z.2 0 := by
  rw [priorRead,Warm.fresh,mem_support_bind_iff] at h
  obtain ⟨word,_,hz⟩ := h
  rw [support_pure,Set.mem_singleton_iff] at hz
  subst z
  exact ⟨rfl,present b hash m word,Warm.exactly_one b hash m word⟩

abbrev Kept (X : Type) := (FieldWord × Table) × Registration ℕ × X

def expose {X Y : Type} (f : X → Y) (z : Kept X) : Kept Y :=
  (z.1,z.2.1,f z.2.2)

noncomputable def following {X : Type} (f : Table → Registration ℕ → ProbComp X) :
    ProbComp (Kept X) :=
  Profile.Prefix.afterRead Before (fun σ => Sample.Setup.joint UnitDraw Reg (f σ))

theorem prefix_bound {X Y : Type} (f : X → Y)
    (left : Table → Registration ℕ → ProbComp X)
    (right : Table → Registration ℕ → ProbComp Y)
    (ε : ℝ≥0∞) (bound : ∀ word, tv (f <$> left (T word) R) (right (T word) R) ≤ ε) :
    tv (expose f <$> following b hash m left) (following b hash m right) ≤ ε := by
  simp only [following,Profile.Prefix.afterRead,Sample.Setup.joint,pure_bind,map_bind]
  refine (weighted Before Before _ _ (fun _ => ε) ?_).trans ?_
  · intro z hz
    have old := (support_prior b hash m hz).1
    have h := (Independent.distance_map (fun v => (z,R,v)) _ _).trans (bound z.1)
    rw [old]
    simp only [Functor.map_map] at h ⊢
    exact h
  · rw [same,zero_add]
    exact average_le _ _ (fun _ _ => le_rfl)

end Row

end DeviceBinding.SharpDate.Privacy
