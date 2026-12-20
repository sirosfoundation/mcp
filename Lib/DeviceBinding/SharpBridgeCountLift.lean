-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeCounted

/-! Adding a randomized count with the same conditional law on both
sides preserves distance when the initial observation is retained.
A simulator timeout remains explicit and is not a wallet refusal.
Public realizability of the supplied count kernel is a separate matter. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest.Online Privacy.Sampled Keyed ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem retained_first {X Y : Type} (f : X → ProbComp Y) (P : ProbComp X) :
    Prod.fst <$> (P >>= fun x => Prod.mk x <$> f x) =ᵈ P := by
  rw [map_bind]
  suffices h : (P >>= fun x => Prod.fst <$> (Prod.mk x <$> f x)) =ᵈ (P >>= pure) by
    simpa only [bind_pure] using h
  apply EvalDistEq.bind_right
  intro x
  rw [Functor.map_map,map_eq_pure_bind]
  exact EvalDistEq.bind_const (f x) (pure x)

private theorem retained_tv {X Y : Type} (f : X → ProbComp Y) (P Q : ProbComp X) :
    tv (P >>= fun x => Prod.mk x <$> f x) (Q >>= fun x => Prod.mk x <$> f x) =
      tv P Q := by
  let : MeasurableSpace X := ⊤
  refine le_antisymm (postprocess P Q _) ?_
  have h := measureETVDist_congr (retained_first f P) (retained_first f Q)
  exact h.symm.trans_le (Independent.distance_map Prod.fst _ _)

variable {Raw : Type}
def withPrice (price : Ordinary Raw → ProbComp ℕ) (v : Ordinary Raw) :
    ProbComp (Ordinary Raw × ℕ) := Prod.mk v <$> price v

theorem price_first (price : Ordinary Raw → ProbComp ℕ) (P : ProbComp (Ordinary Raw)) :
    Prod.fst <$> (P >>= withPrice price) =ᵈ P :=
  retained_first price P

theorem price_tv (price : Ordinary Raw → ProbComp ℕ) (P Q : ProbComp (Ordinary Raw)) :
    tv (P >>= withPrice price) (Q >>= withPrice price) = tv P Q :=
  retained_tv price P Q

local notation "Output" => Privacy.ReadList.Output
local notation "Lift" => Privacy.ReadList.embed

def includePrice (v : Ordinary Raw × ℕ) : Output Raw × Option ℕ :=
  (Lift v.1,some v.2)

def trialPrice (price : Ordinary Raw → ProbComp ℕ) (z : Output Raw) : ProbComp (Option ℕ) :=
  match z.2.2.2.2 with
  | none => pure none
  | some a => some <$> price (z.1,z.2.1,z.2.2.1,z.2.2.2.1,a)

def timeoutPrice (price : Ordinary Raw → ProbComp ℕ) (z : Output Raw) :
    ProbComp (Output Raw × Option ℕ) := Prod.mk z <$> trialPrice price z

theorem timeoutPrice_law (price : Ordinary Raw → ProbComp ℕ) (P : ProbComp (Ordinary Raw)) :
    includePrice <$> (P >>= withPrice price) =
      ((Lift <$> P) >>= timeoutPrice price) := by
  rw [map_bind,bind_map_left]
  have step (a : Ordinary Raw) : trialPrice price (Lift a) = some <$> price a := rfl
  simp only [withPrice,timeoutPrice,step,Functor.map_map]
  rfl

theorem timeoutPrice_tv (price : Ordinary Raw → ProbComp ℕ) (P : ProbComp (Ordinary Raw))
    (Q : ProbComp (Output Raw)) :
    tv (includePrice <$> (P >>= withPrice price)) (Q >>= timeoutPrice price) =
      tv (Lift <$> P) Q := by
  rw [timeoutPrice_law]
  exact retained_tv (trialPrice price) _ _

variable [DecidableEq Address] (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt) (price : Ordinary Raw → ProbComp ℕ)
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "View" => view R r i dummy path
local notation "Count" => countedView R r i dummy path
local notation "Cap" => Profile.Lookups.simulate Draw Regs r path (fun _ => none)

theorem priced_bounded
    (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)
    (reproduced : Count =ᵈ (View >>= withPrice price))
    (q : ℕ) (bound : ∀ p, (path p).length ≤ q)
    (m : ℕ) (size : ∀ p, (path p).toFinset.card ≤ m) (k : ℕ) :
    tv (includePrice <$> Count) (Cap ((m+1)^3*k) >>= timeoutPrice price) ≤
      ((2 : ℝ≥0∞)^k)⁻¹ := by
  let : MeasurableSpace (Output Raw × Option ℕ) := ⊤
  refine Eq.trans_le (measureETVDist_congr (reproduced.map includePrice) EvalDistEq.rfl) ?_
  refine (timeoutPrice_tv price View (Cap ((m+1)^3*k))).trans_le ?_
  exact bounded Draw Regs r path i _ (inspect r) q bound ok
    (one_original R r i dummy path ok) m size k

end DeviceBinding.SharpDate.Bridge
