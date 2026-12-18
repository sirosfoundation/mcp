-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeWordIssue

/-! Recover the execution-count law even jointly with the full original draw.
The sampling program takes only the ordinary observation. The private
fields are retained for the equality of laws and do not enter that program. -/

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

noncomputable def withCount := counted r <$> Whole

theorem at_four : withCount R r i dummy path (some 3) = countedView R r i dummy path := rfl

include ok

theorem original_count :
    (fun z => (first z,z.2.2.2)) <$> Whole =ᵈ (do
      let x ← Exp
      Prod.mk x <$> Fee (observe r (inspect r x))) := by
  simp only [Sample.Recorded.trials,Sample.Recorded.reference,Sample.Setup.joint,
    Sample.Recorded.full,Sample.Recorded.plain,pure_bind,map_bind,Functor.map_map,
    bind_map_left,bind_assoc]
  apply EvalDistEq.bind_right
  intro k
  let params := R.parameters k
  have pre := ReadList.start_law path (Profile.Lookups.request i) params (k : BLSScalar)
    (R.policy params)
  change start params k (R.policy params) (V).client = _ at pre
  rw [Sample.Recorded.playAt,Sample.Recorded.originalAt,pre]
  simp only [bind_assoc,pure_bind,map_bind,Functor.map_map,bind_map_left]
  apply EvalDistEq.bind_right
  rintro ⟨answers,σ⟩
  apply EvalDistEq.bind_right
  intro e
  apply EvalDistEq.bind_right
  intro n
  exact issue_count R r i dummy ok limit k answers σ e n

theorem public_count :
    withCount R r i dummy path limit =ᵈ (View >>= withPrice Fee) := by
  have law := (original_count R r i dummy path ok limit).map
    (fun z => (observe r (inspect r z.1),z.2))
  rw [Functor.map_map,map_bind] at law
  simp only [Functor.map_map] at law
  rw [view,bind_map_left]
  exact law

theorem count_transfer (Q : ProbComp (Ordinary Raw)) :
    tv (withCount R r i dummy path limit) (Q >>= withPrice Fee) = tv View Q := by
  let : MeasurableSpace (Ordinary Raw × ℕ) := ⊤
  refine Eq.trans (measureETVDist_congr (public_count R r i dummy path ok limit)
    EvalDistEq.rfl) ?_
  exact price_tv Fee View Q

variable (q : ℕ) (bound : ∀ params, (path params).length ≤ q)
include bound

theorem equal_counts (j : Inputs Raw) (other : Packet)
    (right : Profile.admitted Regs (Profile.Prefix.scope r (fun _ => none)) j) :
    withCount R r i dummy path limit =ᵈ withCount R r j other path limit := by
  have eq := equal_views Draw Regs r path i _ (inspect r) q bound ok
    (one_original R r i dummy path ok) j _ (inspect r) right
    (one_original R r j other path right)
  exact (public_count R r i dummy path ok limit).trans
    ((eq.bind_left (withPrice Fee)).trans (public_count R r j other path right limit).symm)

end DeviceBinding.SharpDate.Bridge
