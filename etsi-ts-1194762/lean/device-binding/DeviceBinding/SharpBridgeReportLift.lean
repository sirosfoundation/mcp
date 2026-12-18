-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeCountLift

/-! A common conditional report preserves distance on the retained
verifier view. The intended report is a count paired with one recovery
bit. The outer option records a simulator timeout independently of
any ordinary refusal or failed recovery. The supplied kernel must be
justified separately for the particular experiment. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest.Online Privacy.Sampled Keyed ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem report_kernel_first {X Y : Type} (f : X → ProbComp Y) (P : ProbComp X) :
    Prod.fst <$> (P >>= fun x => Prod.mk x <$> f x) =ᵈ P := by
  rw [map_bind]
  suffices h : (P >>= fun x => Prod.fst <$> (Prod.mk x <$> f x)) =ᵈ (P >>= pure) by
    simpa only [bind_pure] using h
  apply EvalDistEq.bind_right
  intro x
  rw [Functor.map_map,map_eq_pure_bind]
  exact EvalDistEq.bind_const (f x) (pure x)

private theorem report_kernel_tv {X Y : Type} (f : X → ProbComp Y) (P Q : ProbComp X) :
    tv (P >>= fun x => Prod.mk x <$> f x) (Q >>= fun x => Prod.mk x <$> f x) =
      tv P Q := by
  let : MeasurableSpace X := ⊤
  refine le_antisymm (postprocess P Q _) ?_
  have h := measureETVDist_congr (report_kernel_first f P) (report_kernel_first f Q)
  exact h.symm.trans_le (Independent.distance_map Prod.fst _ _)

variable {Raw α : Type}
def withReport (price : Ordinary Raw → ProbComp α) (v : Ordinary Raw) :
    ProbComp (Ordinary Raw × α) := Prod.mk v <$> price v

theorem report_first (price : Ordinary Raw → ProbComp α) (P : ProbComp (Ordinary Raw)) :
    Prod.fst <$> (P >>= withReport price) =ᵈ P :=
  report_kernel_first price P

theorem report_tv (price : Ordinary Raw → ProbComp α) (P Q : ProbComp (Ordinary Raw)) :
    tv (P >>= withReport price) (Q >>= withReport price) = tv P Q :=
  report_kernel_tv price P Q

local notation "Output" => Privacy.ReadList.Output
local notation "Lift" => Privacy.ReadList.embed

def includeReport (v : Ordinary Raw × α) : Output Raw × Option α :=
  (Lift v.1,some v.2)

def trialReport (price : Ordinary Raw → ProbComp α) (z : Output Raw) : ProbComp (Option α) :=
  match z.2.2.2.2 with
  | none => pure none
  | some a => some <$> price (z.1,z.2.1,z.2.2.1,z.2.2.2.1,a)

def timeoutReport (price : Ordinary Raw → ProbComp α) (z : Output Raw) :
    ProbComp (Output Raw × Option α) := Prod.mk z <$> trialReport price z

theorem timeoutReport_none (price : Ordinary Raw → ProbComp α) (z : Output Raw)
    (miss : z.2.2.2.2 = none) : timeoutReport price z = pure (z,none) := by
  simp [timeoutReport,trialReport,miss]

theorem timeoutReport_law (price : Ordinary Raw → ProbComp α) (P : ProbComp (Ordinary Raw)) :
    includeReport <$> (P >>= withReport price) =
      ((Lift <$> P) >>= timeoutReport price) := by
  rw [map_bind,bind_map_left]
  have step (a : Ordinary Raw) : trialReport price (Lift a) = some <$> price a := rfl
  simp only [withReport,timeoutReport,step,Functor.map_map]
  rfl

theorem timeoutReport_tv (price : Ordinary Raw → ProbComp α) (P : ProbComp (Ordinary Raw))
    (Q : ProbComp (Output Raw)) :
    tv (includeReport <$> (P >>= withReport price)) (Q >>= timeoutReport price) =
      tv (Lift <$> P) Q := by
  rw [timeoutReport_law]
  exact report_kernel_tv (trialReport price) _ _

variable [DecidableEq Address] (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt) (price : Ordinary Raw → ProbComp α)
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "View" => view R r i dummy path
local notation "Cap" => Profile.Lookups.simulate Draw Regs r path (fun _ => none)

theorem report_bounded
    (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)
    {reports : ProbComp (Ordinary Raw × α)}
    (reproduced : reports =ᵈ (View >>= withReport price))
    (q : ℕ) (bound : ∀ p, (path p).length ≤ q)
    (m : ℕ) (size : ∀ p, (path p).toFinset.card ≤ m) (k : ℕ) :
    tv (includeReport <$> reports) (Cap ((m+1)^3*k) >>= timeoutReport price) ≤
      ((2 : ℝ≥0∞)^k)⁻¹ := by
  let : MeasurableSpace (Output Raw × Option α) := ⊤
  refine Eq.trans_le (measureETVDist_congr (reproduced.map includeReport) EvalDistEq.rfl) ?_
  refine (timeoutReport_tv price View (Cap ((m+1)^3*k))).trans_le ?_
  exact bounded Draw Regs r path i _ (inspect r) q bound ok
    (one_original R r i dummy path ok) m size k

end DeviceBinding.SharpDate.Bridge
