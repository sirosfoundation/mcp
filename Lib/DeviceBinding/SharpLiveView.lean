-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpLiveSampled
import DeviceBinding.SharpPrivacyKey

/-! Privacy observation on the very run scored for honest recovery.
Retain the issuer key for the observer. Erase the extracted private
data, reruns, signing record and cost, including on failure. -/

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest OracleComp OracleSpec ENNReal
open Honest.Online Privacy Privacy.Sampled
variable {Raw : Type} (s : Scope) (R : Registration Raw) (i j : Inputs Raw)

def observer (z : Run Raw) : BLSScalarˣ × Published :=
  (z.1,fromTrial s R z.1 (attachReplay z.2).1)

variable [DecidableEq Address]

noncomputable def observation : ProbComp (BLSScalarˣ × Published) :=
  observer s R <$> R.sampled (R.replayHolder (plan s i))

theorem observe_law : observation s R i =ᵈ keyReal s R i := by
  have eq := (R.sampled_replay_original (plan s i)).map
    (fun z => (z.1,fromTrial s R z.1 z.2))
  rw [Functor.map_map,Functor.map_map] at eq
  exact eq

theorem observe_empty (cov : ∀ p, R.Installed p → good s R i p)
    (empty : ∀ p, R.Installed p → s.prior p = fun _ => none) :
    observation s R i =ᵈ keySimulated s R :=
  (observe_law s R i).trans (key_fresh s R i cov empty)

theorem observe_two (cov : ∀ p, R.Installed p → good s R i p ∧ good s R j p)
    (empty : ∀ p, R.Installed p → s.prior p = fun _ => none) :
    observation s R i =ᵈ observation s R j :=
  (observe_empty s R i (fun p hp => (cov p hp).1) empty).trans
    (observe_empty s R j (fun p hp => (cov p hp).2) empty).symm

end DeviceBinding.SharpDate.Keyed.Live
