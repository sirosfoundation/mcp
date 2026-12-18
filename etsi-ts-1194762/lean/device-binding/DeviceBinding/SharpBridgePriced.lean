-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeFour
import DeviceBinding.SharpBridgeFramed
import DeviceBinding.SharpBridgeWins
import DeviceBinding.SharpBridgeLimits

/-! Price the actual scored trial by the honest unfiltered joint law. The
calculation is specific to the installed client, its admission and replay.
It uses the original holder output, actual siblings and logged record. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt)

variable [DecidableEq Address]
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Read" => Profile.Lookups.read path
local notation "Runs" => Profile.AfterKey.runs Draw Regs Read r i
local notation "Exp" => Sample.Recorded.reference Draw Regs V
local notation "Init" => Profile.Prefix.scope r (fun _ => none)

local notation "Hit" => Sample.Recorded.hits Draw Regs V
variable (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)

local notation "Active" => Sample.Recorded.trials Draw Regs V 3 (some 3)
local notation "ReplayAll" => Sample.Setup.trial Draw Regs V 3 (some 3)

local notation "A" => (1 - Honest.fee)^3
local notation "E" => Replay.HonestRun.hitRate
local notation "D" => tv (view R r i dummy path) (Profile.AfterKey.publicView Draw Regs Read r)
local notation "Simple" => Sample.Setup.trial Draw Regs V 3
local notation "Whole" => Sample.Recorded.trials Draw Regs V 3
local notation "Fee" => (fun lim => Sample.Setup.charge Draw Regs (Sample.reporterAt V 3 lim))
variable (q : ℕ) (bound : ∀ p, (path p).length ≤ q)

theorem four_report :
    Fee (some 3) = Pr{let z ← Runs}[
      Profile.reportsWin (Profile.Prefix.scope r z.1.2) i z.2] := by
  dsimp only
  rw [← Sample.Setup.scores,Sample.Setup.submitted,prEvent_map,
    ← (Sample.Recorded.trial_law Draw Regs V 3 (some 3)).prEvent_eq,prEvent_map,
    ← (four_law R r i dummy path).prEvent_eq,prEvent_map]
  exact prEvent_congr_of_support _ _ _ (fun z hz => won_iff R r i dummy path (some 3) hz)

theorem four_miss :
    Pr{let z ← ReplayAll}[Sample.FrameMiss z.1 V z.2] =
    Pr{let z ← Runs}[Profile.Prefix.accepts r i z ∧
      ¬ Profile.framed (Profile.Prefix.scope r z.1.2) i z.2] := by
  rw [← (Sample.Recorded.trial_law Draw Regs V 3 (some 3)).prEvent_eq,prEvent_map,
    ← (four_law R r i dummy path).prEvent_eq,prEvent_map]
  exact prEvent_congr_of_support _ _ _ (fun z hz => frame_miss_iff R r i dummy path (some 3) hz)

include ok in
theorem fee_clipped (t : ℕ) (ht : 3 ≤ t) :
    Fee (some t) = Fee none := by
  dsimp only
  rw [← Sample.Setup.scores,Sample.Setup.submitted,prEvent_map,
    ← (Sample.Recorded.trial_law Draw Regs V 3 (some t)).prEvent_eq,prEvent_map,
    ← Sample.Setup.scores,Sample.Setup.submitted,prEvent_map,
    ← (Sample.Recorded.trial_law Draw Regs V 3 none).prEvent_eq,prEvent_map,
    (trials_clipped R r i dummy path ok t ht).prEvent_eq,prEvent_map]
  rfl

include ok bound
theorem uncapped :
    Pr{let z ← Simple none}[Sample.FrameMiss z.1 V z.2] = A - (A - D) * E ∧
    Fee none = 0 := by
  have law := Profile.Lookups.one_show Draw Regs r i path q q bound
    (fun p => (List.toFinset_card_le (path p)).trans (bound p)) ok
  have eq := (hit_distance R r i dummy path ok q bound).symm.trans
    ((honest_contact R r i dummy path ok).trans law.simulation.symm)
  constructor
  · rw [← frame_clipped R r i dummy path ok 3 le_rfl,four_miss,eq,law.framed_miss]
  · rw [← fee_clipped R r i dummy path ok 3 le_rfl,four_report,prEvent_eq_zero_iff]
    intro z hz
    exact (Profile.honest_score (Profile.Prefix.scope r z.1.2) i (law.ledger z hz)).2.1

theorem sufficient (t : ℕ) (ht : 3 ≤ t) :
    Pr{let z ← Simple (some t)}[Sample.FrameMiss z.1 V z.2] = A - (A - D) * E ∧
    Fee (some t) = 0 := by
  rw [frame_clipped R r i dummy path ok t ht,fee_clipped R r i dummy path ok t ht]
  exact uncapped R r i dummy path ok q bound

end DeviceBinding.SharpDate.Bridge
