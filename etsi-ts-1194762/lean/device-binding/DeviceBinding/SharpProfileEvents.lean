-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileExample
import DeviceBinding.SharpReplayWarmRepeat

/-! Separate the three events on the typed fixed-tape strategy. One
saved DATE reply can preclude the required sibling even on an accepted
credential which does have an explanatory issuance. This says nothing
about the refusal probability of an unrelated signing policy. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace Example

private theorem strict {A : Type} (src : ProbComp A) (small big : A → Prop)
    (sub : ∀ a, small a → big a)
    (gap : 0 < Pr{let z ← src}[big z ∧ ¬ small z]) :
    Pr{let z ← src}[small z] < Pr{let z ← src}[big z] := by
  have mass := prEvent_eq_prEvent_and_add_prEvent_and_not src big small
  have all : Pr{let z ← src}[big z ∧ small z] = Pr{let z ← src}[small z] :=
    prEvent_congr _ _ _ (fun z => ⟨And.right,fun hz => ⟨sub z hz,hz⟩⟩)
  rw [all] at mass
  refine lt_of_le_of_ne (prEvent_mono src small big sub) ?_
  intro eq
  have minus := congrArg (fun x => x - Pr{let z ← src}[small z]) mass
  rw [ENNReal.add_sub_cancel_left (prEvent_ne_top _),← eq,tsub_self] at minus
  exact gap.ne' minus.symm

variable (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32)
    (fallback : Packet) [DecidableEq Address]

local notation "R" => PairTest.registration b
local notation "V" => Warm.strategy b hash old 0 fallback
local notation "T" => Sample.play (R) V 3 none
local notation "O" => Sample.original (R) V
local notation "Lost" => Sample.FrameMiss (R) V
local notation "No" => Sample.NoRow (R) V

def checkedPacket (z : Sample.View ℕ Replay.Nonce32) : Prop :=
  Replay.Accepted ((R).parameters z.1) Fixture.request
    (Replay.nonce32 z.2.2.1) hash z.1 z.2.2.2

/-- The gap concerns this particular recovery algorithm. Both successful
delivery and a supported but undelivered packet have strictly positive
probability on one unchanged program. -/
theorem strict_events :
    Pr{let z ← O}[No z] < Pr{let z ← T}[Lost z] ∧
    Pr{let z ← T}[Lost z] < Pr{let z ← O}[checkedPacket b hash z] := by
  have project := Sample.original_law (R) V 3 none 1 1 (Warm.budgets b hash old 0 fallback)
  rw [← project.prEvent_eq,prEvent_map,← project.prEvent_eq (checkedPacket b hash),prEvent_map]
  constructor
  · apply strict
    · exact fun z bad => (Sample.same_miss (R) V z).mpr (Sample.forget_miss (R) V z bad)
    · apply lt_of_lt_of_le (Warm.repeated_positive b hash old fallback 0)
      apply prEvent_mono
      rintro _ ⟨a,z,n,rfl,h⟩
      exact ⟨h.miss,fun bad => bad.2 h.explained⟩
  · apply strict
    · exact fun _ bad => bad.1
    · apply lt_of_lt_of_le (Warm.fresh_positive b hash old 0 fallback 0)
      apply prEvent_mono
      rintro _ ⟨n,_,a,z,s,rfl,h⟩
      exact ⟨h.accepted,fun bad => bad.2 h.framed⟩

end Example

end DeviceBinding.SharpDate.Profile
