-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileGap
import DeviceBinding.SharpHonestCapSampled

/-! A public holder with one signing call and at most four complete
runs. Only the cost counter can change relative to the original live
experiment. No bound on the size of the prior table is required. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace Capped

variable {Raw I : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (s : Scope) (i j : Inputs Raw)
local notation "P" => plan s i

def clip (z : Trace Raw) : Trace Raw := (z.1,clipRun z.2)

variable [DecidableEq Address]

noncomputable def play : ProbComp (Trace Raw) :=
  Sample.Setup.joint draw reg (fun R => R.sampled (R.cappedHolder P))

local notation "T" => play draw reg s i
local notation "U" => live draw reg s i
local notation "A" => (1 - Honest.fee)^3
local notation "E" => Replay.HonestRun.hitRate
local notation "D" => tv (observe s <$> T) (simulator draw reg s)
variable (ok : admitted reg s i)
include ok

theorem clip_law : T =ᵈ clip <$> U := by
  rw [live,play,Sample.Setup.joint,Sample.Setup.joint,map_bind]
  apply EvalDistEq.bind_right
  intro u
  have eq := ((reg u).sampled_clipped P (ok u)).map (Prod.mk (reg u))
  rw [Functor.map_map] at eq ⊢
  exact eq

theorem original_law :
    (fun z => (z.1,z.2.1,(attachReplay z.2.2).1)) <$> T =ᵈ
      Sample.Setup.joint draw reg (fun R =>
        (fun z => (z.1,attach z.2)) <$> R.sampled (R.holderClient P)) := by
  refine ((clip_law draw reg s i ok).map _).trans ?_
  rw [Functor.map_map]
  exact original draw reg s i

theorem observed : observe s <$> T =ᵈ viewLaw draw reg s i := by
  refine ((clip_law draw reg s i ok).map _).trans ?_
  rw [Functor.map_map]
  exact EvalDistEq.rfl

theorem privacy (other : admitted reg s j) :
    observe s <$> T =ᵈ observe s <$> play draw reg s j :=
  (observed draw reg s i ok).trans
    ((Profile.two draw reg s i j ok other).trans (observed draw reg s j other).symm)

theorem support_law {z} (hz : z ∈ support T) :
    counter z.2.2 ≤ 4 ∧ attributed s i z := by
  rw [support_eq_of_evalDistEq (clip_law draw reg s i ok),support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  have facts := ledger draw reg s i ok hy
  exact ⟨Nat.min_le_right _ 4,facts.row,facts.reader,facts.honest⟩

theorem one_show :
    (∀ u p, IsQueryBoundP ((reg u).cappedHolder P p)
      (fun a => a.isRight = true) 1) ∧
    (∀ z ∈ support T, counter z.2.2 ≤ 4) ∧
    Pr{let z ← T}[accepted s i z] = A ∧
    D = Pr{let z ← T}[touched s i z] ∧
    Pr{let z ← T}[accepted s i z ∧ delivered s i z] = (A - D) * E ∧
    Accounting s i T ((A - D) * E) := by
  have law := clip_law draw reg s i ok
  have acc : Pr{let z ← T}[accepted s i z] = A := by
    rw [law.prEvent_eq,prEvent_map]
    exact acceptance draw reg s i ok
  have contact : D = Pr{let z ← T}[touched s i z] := by
    let : MeasurableSpace (Registration Raw × Visible) := ⊤
    rw [tv,measureETVDist_congr (observed draw reg s i ok) EvalDistEq.rfl,
      law.prEvent_eq,prEvent_map]
    exact loss draw reg s i ok
  have got : Pr{let z ← T}[accepted s i z ∧ delivered s i z] = (A - D) * E := by
    rw [contact,law.prEvent_eq,law.prEvent_eq,prEvent_map,prEvent_map]
    exact successes draw reg s i ok
  exact ⟨fun u => (reg u).capped_calls P,fun _ hz => (support_law draw reg s i ok hz).1,
    acc,contact,got,accounting s i T _ (fun _ hz => (support_law draw reg s i ok hz).2) acc got⟩

end Capped

end DeviceBinding.SharpDate.Profile
