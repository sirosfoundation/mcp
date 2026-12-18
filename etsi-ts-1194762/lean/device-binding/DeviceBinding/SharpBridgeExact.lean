-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgePriced
import DeviceBinding.SharpBridgeThreshold

/-! Exact honest-client probabilities for the same scored trials used in
the general recovery inequality. This is specific to one client. A zero
report charge for that client is no security bound for other clients. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


def verified {Raw : Type} (r : Profile.Rules)
    (z : Registration Raw × Sample.Trial Raw Replay.Nonce32) : Prop :=
  let k := z.2.1.1
  let p := z.1.parameters k
  Replay.Accepted p (r.range p) (Replay.nonce32 z.2.1.2.2.1) r.hash k z.2.1.2.2.2.1

def returnedFrame {Raw : Type} (r : Profile.Rules)
    (z : Registration Raw × Sample.Trial Raw Replay.Nonce32) : Prop :=
  let k := z.2.1.1
  let p := z.1.parameters k
  Framed p (r.range p) (Replay.nonce32 z.2.1.2.2.1) r.hash k (z.1.policy p)
    z.2.1.2.1 z.2.1.2.2.2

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

local notation "Trial" => (Registration Raw × Sample.Trial Raw Replay.Nonce32)
local notation "Yes" => verified r (Raw := Raw)
local notation "Got" => returnedFrame r (Raw := Raw)

theorem short_fee (t : ℕ) (ht : t < 3) : Fee (some t) = 0 := by
  dsimp only
  rw [← Sample.Setup.scores,Sample.Setup.submitted,prEvent_map,
    ← (Sample.Recorded.trial_law Draw Regs V 3 (some t)).prEvent_eq,prEvent_map,
    prEvent_eq_zero_iff]
  intro z hz
  have off := no_short_return R r i dummy path t ht hz
  change ¬ Wins (z.1.parameters z.2.2.1.1) z.2.2.1.1 z.2.2.1.2.1
    (submit _ _ _ _ z.2.2.1.2.2.2)
  simp [submit,off,Wins]

include ok bound
theorem acceptance (limit : Option ℕ) : Pr{let z ← Simple limit}[Yes z] = A := by
  rw [← (Sample.Recorded.trial_law Draw Regs V 3 limit).prEvent_eq,prEvent_map]
  have result := (installed R r i dummy path ok q q limit bound
    (fun p => (List.toFinset_card_le (path p)).trans (bound p))).accept
  rw [← (first_law R r i dummy path limit).prEvent_eq,prEvent_map] at result
  exact result

theorem uncapped_return :
    Pr{let z ← Simple none}[Yes z ∧ Got z] = (A - D) * E := by
  have law := Profile.Lookups.one_show Draw Regs r i path q q bound
    (fun p => (List.toFinset_card_le (path p)).trans (bound p)) ok
  have eq := (hit_distance R r i dummy path ok q bound).symm.trans
    ((honest_contact R r i dummy path ok).trans law.simulation.symm)
  have cut := prEvent_eq_prEvent_and_add_prEvent_and_not (Simple none) (Yes) (Got)
  rw [acceptance R r i dummy path ok q bound none] at cut
  have miss : Pr{let z ← Simple none}[Yes z ∧ ¬ Got z] = A - (A - D) * E :=
    (uncapped R r i dummy path ok q bound).1
  rw [miss,eq] at cut
  rw [eq]
  have h := prEvent_eq_prEvent_and_add_prEvent_and_not Runs (Profile.Prefix.accepts r i)
    (fun z => Profile.framed (Profile.Prefix.scope r z.1.2) i z.2)
  have fin : Pr{let z ← Runs}[Profile.Prefix.accepts r i z ∧
    ¬ Profile.framed (Profile.Prefix.scope r z.1.2) i z.2] ≠ ⊤ := prEvent_ne_top _
  rw [law.acceptance,law.framed_return,law.framed_miss] at h
  rw [law.framed_miss] at fin
  exact (ENNReal.add_left_inj fin).mp (cut.symm.trans h)

theorem at_cap (t : ℕ) :
    Pr{let z ← Simple (some t)}[Yes z ∧ Got z] = (if 3 ≤ t then (A - D) * E else 0) ∧
    Fee (some t) = 0 := by
  by_cases ht : 3 ≤ t
  · rw [ite_eq_left ht]
    refine ⟨?_,(sufficient R r i dummy path ok q bound t ht).2⟩
    rw [← uncapped_return R r i dummy path ok q bound,
      ← (Sample.Recorded.trial_law Draw Regs V 3 (some t)).prEvent_eq,prEvent_map,
      ← (Sample.Recorded.trial_law Draw Regs V 3 none).prEvent_eq,prEvent_map,
      (trials_clipped R r i dummy path ok t ht).prEvent_eq,prEvent_map]
    rfl
  · rw [ite_eq_right ht]
    exact ⟨short_frame_zero R r i dummy path t (by omega),short_fee R r i dummy path t (by omega)⟩

end DeviceBinding.SharpDate.Bridge
