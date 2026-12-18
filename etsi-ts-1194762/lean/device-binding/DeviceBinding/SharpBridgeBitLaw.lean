-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeWordBounds
import DeviceBinding.SharpBridgeOccupancy
import DeviceBinding.SharpReplayMetric

/-! The count is public postprocessing of a release marker and the prior
occupancy pattern. The mean is for the same counter used in the sampled
issuer theorem. Neither statement exposes the auxiliary replays. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Rewinding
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

def restrictCount : Option ℕ → ℕ → ℕ
  | none => id
  | some t => fun k => min k (t+1)

noncomputable def bitPrice (hash : Digest) (v : Ordinary Raw) : ProbComp ℕ :=
  costFromBits (restrictCount limit) (occupancy hash v)

omit [DecidableEq Address] in
theorem bits_suffice (hash : Digest) (v : Ordinary Raw) :
    publicCost (wordsAt limit) hash v =ᵈ bitPrice limit hash v := by
  cases limit with
  | none => exact fullCost_bits hash v
  | some t => exact cappedCost_bits t hash v

include ok

theorem bit_law :
    Count =ᵈ (View >>= withPrice (bitPrice limit r.hash)) := by
  refine (public_count R r i dummy path ok limit).trans ?_
  apply EvalDistEq.bind_right
  intro v
  exact (bits_suffice limit r.hash v).map (Prod.mk v)

theorem bit_distance (Q : ProbComp (Ordinary Raw)) :
    tv Count (Q >>= withPrice (bitPrice limit r.hash)) = tv View Q := by
  let : MeasurableSpace (Ordinary Raw × ℕ) := ⊤
  refine Eq.trans (measureETVDist_congr (bit_law R r i dummy path ok limit)
    EvalDistEq.rfl) ?_
  exact price_tv (bitPrice limit r.hash) View Q

theorem count_clipped :
    Count =ᵈ (fun z => (z.1, restrictCount limit z.2)) <$> Full := by
  refine (public_count R r i dummy path ok limit).trans ?_
  refine EvalDistEq.trans ?_ ((public_count R r i dummy path ok none).symm.map _)
  rw [map_bind]
  apply EvalDistEq.bind_right
  intro v
  simp only [withPrice,publicCost]
  cases limit <;> cases priceInputs r.hash v <;>
    simp only [map_pure,Functor.map_map,wordsAt,restrictCount,id_eq,
      min_eq_left (Nat.le_add_left 1 _)] <;> rfl

theorem trial_mean :
    let actual := expRuns (Prod.snd <$> Sample.Setup.trial Draw Regs V 3 none)
    actual = 1 + Session.average View (extraRuns r.hash) ∧ actual ≤ 4 := by
  dsimp only
  rw [trial_metric R r i dummy path none]
  exact mean_all R r i dummy path ok

theorem trial_tail :
    Pr{let z ← Sample.Setup.trial Draw Regs V 3 none}[4 < z.2.2] ≤
      Hit / Fintype.card FieldWord := by
  rw [← (Sample.Recorded.trial_law Draw Regs V 3 none).prEvent_eq,prEvent_map]
  exact (over_four R r i dummy path ok).2

end DeviceBinding.SharpDate.Bridge
