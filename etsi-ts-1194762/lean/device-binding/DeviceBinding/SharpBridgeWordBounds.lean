-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeWordLaw
import DeviceBinding.SharpReplayMean

/-! Privacy, tail and mean with the actual run counter. Stopping is one complete
execution. A timeout is a separate simulator result. The tail concerns the
uncapped extraction experiment for this client, including the original. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type} (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt) [DecidableEq Address]
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Exp" => Sample.Recorded.reference Draw Regs V
variable (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)
variable (limit : Option ℕ)
local notation "Fee" => publicCost (wordsAt limit) r.hash
local notation "Whole" => Sample.Recorded.trials Draw Regs V 3 limit

local notation "View" => view R r i dummy path
local notation "Hit" => Sample.Recorded.hits Draw Regs V
local notation "Read" => Profile.Lookups.read path
local notation "Sim" => Profile.AfterKey.publicView Draw Regs Read r

local notation "Count" => withCount R r i dummy path limit
local notation "Full" => withCount R r i dummy path none
local notation "Plain" => Sample.Recorded.trials Draw Regs V 3 none
local notation "Cap" => Profile.Lookups.simulate Draw Regs r path (fun _ => none)

open Rewinding
include ok

theorem over_four :
    Pr{let z ← Plain}[4 < z.2.2.2] = Session.average View (tailCharge r.hash) ∧
    Pr{let z ← Plain}[4 < z.2.2.2] ≤ Hit / Fintype.card FieldWord := by
  have E := (public_count R r i dummy path ok none).prEvent_eq (fun z => 4 < z.2)
  rw [withCount,prEvent_map] at E
  have eq : Pr{let v ← View}[contactBit r.hash v] = Hit := by
    rw [view,prEvent_map,hit_mass R r i dummy path ok]
    exact prEvent_congr_of_support _ _ _ (fun z _ => contact_observe r (inspect r z))
  refine ⟨E.trans (public_exact View r.hash),?_⟩
  rw [← eq]
  exact E.trans_le (public_tail View r.hash)

theorem mean_all :
    expRuns Full = 1 + Session.average View (extraRuns r.hash) ∧ expRuns Full ≤ 4 := by
  have eq := expectedCalls_eq_of_evalDistEq (public_count R r i dummy path ok none)
  rw [expRuns_eq_expectedCalls,eq,← expRuns_eq_expectedCalls]
  exact ⟨public_mean View r.hash,public_mean_le View r.hash⟩

variable (q : ℕ) (bound : ∀ params, (path params).length ≤ q)
include bound

theorem counted_distance :
    tv Count (Sim >>= withPrice Fee) = Hit :=
  (count_transfer R r i dummy path ok limit Sim).trans
    (hit_distance R r i dummy path ok q bound).symm

theorem counted_bounded (m : ℕ) (size : ∀ params, (path params).toFinset.card ≤ m)
    (k : ℕ) :
    tv (includePrice <$> Count) (Cap ((m+1)^3*k) >>= timeoutPrice Fee) ≤
      ((2 : ℝ≥0∞)^k)⁻¹ := by
  let : MeasurableSpace (Privacy.ReadList.Output Raw × Option ℕ) := ⊤
  refine Eq.trans_le (measureETVDist_congr
    ((public_count R r i dummy path ok limit).map includePrice) EvalDistEq.rfl) ?_
  refine (timeoutPrice_tv Fee View (Cap ((m+1)^3*k))).trans_le ?_
  exact bounded Draw Regs r path i _ (inspect r) q bound ok
    (one_original R r i dummy path ok) m size k

end DeviceBinding.SharpDate.Bridge
