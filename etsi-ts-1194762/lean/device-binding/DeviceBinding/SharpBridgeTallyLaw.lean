-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeTallyIssue
import DeviceBinding.SharpBridgeSiblingFlag
import DeviceBinding.SharpBridgeReportLift

/-! Sample a return bit and run count using the ordinary designated-verifier
view. Real signing, all stops and the exact positions of prior replies
remain in the law. The bit marks successful recovery. The sibling data stay private. -/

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

local notation "Simple" => Sample.Setup.trial Draw Regs V 3 limit
variable (q : ℕ) (bound : ∀ params, (path params).length ≤ q)

local notation "Kernel" => publicTally limit r.hash

noncomputable def tally (r : Profile.Rules) (z : ScoredTrace Raw) : Ordinary Raw × ℕ × Bool :=
  (observe r (inspect r (first z)),z.2.2.2,siblingFlag z)

noncomputable def withTally := tally r <$> Whole

include ok

theorem original_tally :
    (fun z => (first z,z.2.2.2,siblingFlag z)) <$> Whole =ᵈ (do
      let x ← Exp
      Prod.mk x <$> Kernel (observe r (inspect r x))) := by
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
  exact issue_tally R r i dummy ok limit k answers σ e n

theorem public_tally :
    withTally R r i dummy path limit =ᵈ (View >>= withReport Kernel) := by
  have law := (original_tally R r i dummy path ok limit).map
    (fun z => (observe r (inspect r z.1),z.2))
  rw [Functor.map_map,map_bind] at law
  simp only [Functor.map_map] at law
  rw [view,bind_map_left]
  exact law


theorem tally_fields :
    withTally R r i dummy path limit =ᵈ (View >>= withReport
      (fun v => tallyFromBits limit (occupancy r.hash v) (visibleWords r.hash v))) := by
  refine (public_tally R r i dummy path ok limit).trans ?_
  apply EvalDistEq.bind_right
  intro v
  exact (publicTally_bits limit r.hash v).map (Prod.mk v)

theorem tally_distance (Q : ProbComp (Ordinary Raw)) :
    tv (withTally R r i dummy path limit) (Q >>= withReport Kernel) = tv View Q := by
  let : MeasurableSpace (Ordinary Raw × ℕ × Bool) := ⊤
  refine Eq.trans (measureETVDist_congr (public_tally R r i dummy path ok limit)
    EvalDistEq.rfl) ?_
  exact report_tv Kernel View Q

include bound

theorem equal_tallies (j : Inputs Raw) (other : Packet)
    (right : Profile.admitted Regs (Profile.Prefix.scope r (fun _ => none)) j) :
    withTally R r i dummy path limit =ᵈ withTally R r j other path limit := by
  have eq := equal_views Draw Regs r path i _ (inspect r) q bound ok
    (one_original R r i dummy path ok) j _ (inspect r) right
    (one_original R r j other path right)
  exact (public_tally R r i dummy path ok limit).trans
    ((eq.bind_left (withReport Kernel)).trans (public_tally R r j other path right limit).symm)

end DeviceBinding.SharpDate.Bridge
