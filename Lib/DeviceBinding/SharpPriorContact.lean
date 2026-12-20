-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorEvents
import DeviceBinding.SharpPriorPassed
import DeviceBinding.SharpPriorCount

/-! The exact contact term is measured on the ordinary two-request execution. A prior read affects recovery on release. The issuer still sees the released packet and the actual reported decision. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Privacy.SameDateShow (display auditObserve IssuerView)
open Eligibility (AdmittedWhenSignable BothSignable forced mass)
variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw)
    (i j : Inputs Raw)
local notation "T" => sampleAudit s R i j
variable (ok : AdmittedWhenSignable R i j s)
local notation "O" => sampled s R i j
local notation "F" => FreshView (Raw := Raw) s.hash

/-- This records a real packet whose query addresses intersect the input table. -/
def Touched (hash : Digest) (z : View Raw) : Prop :=
  ∃ n v o, z.2 = some (n,v) ∧ v.1.2.1 = some o ∧
    ∃ t, z.1.initial (Replay.key z.1.params z.1.request n hash o t) ≠ none

include ok

theorem touched_iff (side : Bool) {z} (hz : z ∈ support (O side)) :
    Touched s.hash z ↔ ReachedWith Passed z ∧ ¬ F z := by
  rw [sampled_passed s R i j ok side hz]
  constructor
  · rintro ⟨n,v,o,showed,ho,t,hit⟩
    refine ⟨⟨n,v,showed,ho ▸ Option.some_ne_none _⟩,?_⟩
    intro fresh
    rw [FreshView,showed] at fresh
    obtain ⟨o',ho',empty⟩ := fresh
    obtain rfl := Option.some.inj (ho'.symm.trans ho)
    exact hit (empty t)
  · rintro ⟨⟨n,v,showed,present⟩,miss⟩
    obtain ⟨o,ho⟩ := Option.ne_none_iff_exists'.mp present
    refine ⟨n,v,o,showed,ho,?_⟩
    by_contra! empty
    apply miss
    rw [FreshView,showed]
    exact ⟨o,ho,empty⟩

theorem partition (side : Bool) :
    Pr{let z ← O side}[F z] + Pr{let z ← O side}[Touched s.hash z] =
      mass R i j * (1 - fee) ^ 4 := by
  have yes := (rates s R i j ok side).2.1
  have proj := (sampleAudit_project s R i j side).prEvent_eq (ReachedWith Passed)
  rw [prEvent_map] at proj
  rw [← yes,proj,prEvent_eq_prEvent_and_add_prEvent_and_not (O side) (ReachedWith Passed) F]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply prEvent_congr_of_support
    exact fun z hz => ⟨fun fr => ⟨fresh_passed s R i j ok side hz fr,fr⟩,And.right⟩
  · exact prEvent_congr_of_support _ _ _ (fun z hz => touched_iff s R i j ok side hz)

theorem touched_rate (side : Bool) :
    Pr{let z ← T side}[FirstMatch s R i j side z] =
      (mass R i j * (1 - fee) ^ 4 - Pr{let z ← O side}[Touched s.hash z]) *
        Replay.HonestRun.hitRate := by
  rw [matched s R i j ok side,← partition s R i j ok side,
    ENNReal.add_sub_cancel_right (prEvent_ne_top _)]

theorem count (side : Bool) {z} (hz : z ∈ support (T side)) :
    z.2.2 ≤ 4 ∧ (z.2.2 = 0 ↔ ¬ ReachedWith Passed z.1) ∧
      (0 < z.2.2 ↔ ReachedWith Passed z.1) := by
  have ho : z.1 ∈ support (O side) := by
    rw [← support_eq_of_evalDistEq (sampleAudit_project s R i j side),support_map]
    exact ⟨z,hz,rfl⟩
  have pass : ReachedWith Passed z.1 ↔ PacketShown z := sampled_passed s R i j ok side ho
  rw [pass]
  exact sampleAudit_count s R i j side hz

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
