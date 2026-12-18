-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfilePrefix

/-! Full public history of a prefix drawn before setup. An observer
detects a hit against the very table retained in the real execution.
This makes the exact loss of the specified suppressing simulator
measurable even after averaging the prior. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace Prefix

variable {I Raw H : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (i j : Inputs Raw) [DecidableEq Address] (pre : ProbComp (H × Table))
local notation "U" => scope r
local notation "T" => runs draw reg r i pre
local notation "A" => (1 - Honest.fee)^3
local notation "E" => Replay.HonestRun.hitRate
local notation "Y" => accepts r i
local notation "G" => returns r i
local notation "Hot" => contact r i

noncomputable def realView :=
  afterRead pre (fun t => viewLaw draw reg (U t) i)

noncomputable def publicView :=
  afterRead pre (fun t => simulator draw reg (U t))

local notation "Real" => realView draw reg r i pre
local notation "Sim" => publicView draw reg r pre
local notation "D" => tv Real Sim

theorem on_run :
    (fun z => (z.1,observe (U z.1.2) z.2)) <$> T = Real := by
  rw [runs,afterRead,map_bind,realView,afterRead]
  apply bind_congr
  intro z
  rw [viewLaw,Functor.map_map,Functor.map_map]

variable (ok : admitted reg (scope r (fun _ => none)) i)
include ok

theorem same (other : admitted reg (scope r (fun _ => none)) j) :
    Real =ᵈ realView draw reg r j pre := by
  apply EvalDistEq.bind_right
  intro z
  exact (Profile.two draw reg (U z.2) i j ok other).map (Prod.mk z)

theorem both (other : admitted reg (scope r (fun _ => none)) j) :
    afterRead pre (fun t => Sample.Setup.joint draw reg
      (fun R => Common.sampled (U t) R i j false)) =ᵈ
      afterRead pre (fun t => Sample.Setup.joint draw reg
        (fun R => Common.sampled (U t) R i j true)) := by
  apply EvalDistEq.bind_right
  intro z
  apply EvalDistEq.map
  apply EvalDistEq.bind_right
  intro u
  exact (Common.sampled_privacy (U z.2) (reg u) i j
    (fun p hp => ⟨ok u p hp,other u p hp⟩)).map (Prod.mk (reg u))

theorem exact_loss : D = Pr{let z ← T}[Hot z] := by
  let test := fun z : (H × Table) × Registration Raw × Profile.Visible =>
    Exact.detected (U z.1.2) z.2.2.2.2
  have bound : Exact.Charge test Real Sim := by
    refine Exact.Charge.bind pre _ _ fun z => ?_
    let F := fun t : Registration Raw × Profile.Visible => Exact.detected (U z.2) t.2.2.2
    have row : Exact.Charge F
        (Sample.Setup.joint draw reg (fun R => coinReal (U z.2) R i))
        (simulator draw reg (U z.2)) := by
      refine Exact.Charge.bind draw _ _ ?_
      intro u
      exact (Exact.coin_show (U z.2) (reg u) i (ok u)).post (Prod.mk (reg u)) F
        (fun _ => Iff.rfl)
    let eq := projection draw reg (U z.2) i
    have h : Exact.Charge F (viewLaw draw reg (U z.2) i) (simulator draw reg (U z.2)) := by
      let : MeasurableSpace (Registration Raw × Profile.Visible) := ⊤
      constructor
      · rw [tv,measureETVDist_congr eq EvalDistEq.rfl,eq.prEvent_eq]
        exact row.bound
      · exact row.never
    exact h.post (Prod.mk z) test (fun _ => Iff.rfl)
  rw [bound.exact_tv,← on_run,prEvent_map]
  rfl

theorem release (m : ℕ) (size : ∀ a ∈ support pre, CacheSize a.2 m) :
    Pr{let z ← T}[Y z] = A ∧
    D = Pr{let z ← T}[Hot z] ∧ D ≤ NonceContact.fee32 m ∧
    Pr{let z ← T}[Y z ∧ G z] = (A - D) * E ∧
    completeRuns T (fun z => counter z.2.2.2) ≤ 4 * A := by
  have eq := exact_loss draw reg r i pre ok
  exact ⟨accept_mass draw reg r i pre ok,eq,eq.trans_le (cache draw reg r i pre size ok),
    by rw [eq]; exact return_mass draw reg r i pre ok,expected draw reg r i pre ok⟩

end Prefix

end DeviceBinding.SharpDate.Profile
