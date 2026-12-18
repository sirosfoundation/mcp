-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeVisible

/-! If the four-run analysis also exposes its exact charged counter, then
the ordinary verifier view determines that count away from prior contact.
Censoring contact leaves matching laws. The counter belongs to the replay
experiment and is not an assertion about observed physical time. -/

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

local notation "Observed" => (fun z : ScoredTrace Raw => observe r (inspect r (first z)))
local notation "HitEvent" => (fun z : Ordinary Raw × ℕ => contactBit r.hash (Prod.fst z) = true)
local notation "View" => view R r i dummy path
local notation "Sim" => Profile.AfterKey.publicView Draw Regs Read r

noncomputable def countedView := counted r <$> Active

local notation "WithCount" => countedView R r i dummy path

theorem forget_count : Prod.fst <$> WithCount =ᵈ View := by
  rw [countedView,Functor.map_map]
  exact observer R r i dummy path (some 3)

include ok
theorem hide_contact :
    censor HitEvent <$> WithCount =ᵈ (fun v => censor HitEvent (predict v)) <$> View := by
  have E := (observer R r i dummy path (some 3)).map (fun v => censor HitEvent (predict v))
  refine EvalDistEq.trans ?_ E
  rw [countedView,Functor.map_map,Functor.map_map]
  apply EvalDistEq.of_forall_prEvent_eq
  intro event
  rw [prEvent_map,prEvent_map]
  apply prEvent_congr_of_support
  intro z hz
  by_cases hit : contactBit r.hash (Observed z)
  · change event (censor HitEvent (counted r z)) ↔ event (censor HitEvent (predict (Observed z)))
    simp only [censor, counted, predict, hit, ite_true]
  · rw [off_contact R r i dummy path ok hz hit]

theorem counted_hit :
    Pr{let z ← WithCount}[HitEvent z] = Hit := by
  rw [countedView,prEvent_map,Sample.Recorded.hits,
    ← (first_law R r i dummy path (some 3)).prEvent_eq,prEvent_map]
  exact prEvent_congr_of_support _ _ _ (fun z hz => contact_recorded R r i dummy path ok hz)

theorem prediction : tv WithCount (predict <$> View) ≤ Hit := by
  rw [← counted_hit R r i dummy path ok]
  apply tv_of_censor HitEvent
  rw [Functor.map_map]
  exact hide_contact R r i dummy path ok

variable (q : ℕ) (bound : ∀ p, (path p).length ≤ q)
    (j : Inputs Raw) (other : Packet)
    (right : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) j)
include bound right

theorem counted_pair :
    tv WithCount (countedView R r j other path) ≤ Hit := by
  rw [← counted_hit R r i dummy path ok]
  apply tv_of_censor HitEvent
  have eq := equal_views Draw Regs r path i _ (inspect r) q bound ok
    (one_original R r i dummy path ok) j _ (inspect r) right
    (one_original R r j other path right)
  exact (hide_contact R r i dummy path ok).trans
    ((eq.map (fun v => censor HitEvent (predict v))).trans
      (hide_contact R r j other path right).symm)

end DeviceBinding.SharpDate.Bridge
