-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileLive
import DeviceBinding.SharpPrivacyFixedSampled

/-! A public registration accompanies the designated-verifier view.
All registers use the same test for suppressed prior contact. It can
be evaluated without the issuer log, recovered witness or replay.
The setup index itself is never passed to the simulator. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {I Raw : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (s : Scope) (i j : Inputs Raw) [DecidableEq Address]
local notation "P" => plan s i
local notation "T" => live draw reg s i
local notation "A" => (1 - Honest.fee)^3
local notation "E" => Replay.HonestRun.hitRate
local notation "Y" => accepted s i
local notation "G" => delivered s i
local notation "H" => touched s i

abbrev Visible := BLSScalarˣ × BLSScalar × Published

def observe (z : Trace Raw) : Registration Raw × Visible := (z.1,verifier s z.1 z.2)

noncomputable def viewLaw : ProbComp (Registration Raw × Visible) :=
  observe s <$> T

noncomputable def simulator : ProbComp (Registration Raw × Visible) :=
  Sample.Setup.joint draw reg (fun r => coinSimulated s r)

local notation "R" => viewLaw draw reg s i
local notation "S" => simulator draw reg s
local notation "D" => tv R S

theorem projection :
    R =ᵈ Sample.Setup.joint draw reg (fun r => coinReal s r i) := by
  rw [viewLaw,live,Sample.Setup.joint,map_bind,Sample.Setup.joint]
  apply EvalDistEq.bind_right
  intro u
  have eq := (projected s (reg u) i).map (Prod.mk (reg u))
  rw [Functor.map_map] at eq ⊢
  exact eq

theorem two (ok : admitted reg s i) (other : admitted reg s j) :
    R =ᵈ viewLaw draw reg s j := by
  refine (projection draw reg s i).trans (EvalDistEq.trans ?_ (projection draw reg s j).symm)
  unfold Sample.Setup.joint
  apply EvalDistEq.bind_right
  intro u
  exact (FixedPrior.coin_two s (reg u) i j (fun p hp =>
    ⟨ok u p hp,other u p hp⟩)).map (Prod.mk (reg u))

variable (ok : admitted reg s i)
include ok

theorem loss : D = Pr{let z ← T}[H z] := by
  let : MeasurableSpace (Registration Raw × Visible) := ⊤
  let event := fun z : Registration Raw × Visible => Exact.detected s z.2.2.2
  have h : Exact.Charge event
      (Sample.Setup.joint draw reg (fun r => coinReal s r i)) S := by
    unfold simulator Sample.Setup.joint
    refine Exact.Charge.bind draw _ _ ?_
    intro u
    exact (Exact.coin_show s (reg u) i (ok u)).post (Prod.mk (reg u)) event (fun _ => Iff.rfl)
  rw [tv,measureETVDist_congr (projection draw reg s i) EvalDistEq.rfl]
  refine h.exact_tv.trans ?_
  unfold live Sample.Setup.joint
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum]
  refine tsum_congr fun u => ?_
  rw [prEvent_map,prEvent_map]
  apply congrArg (_ * ·)
  exact (Exact.exact_coin s (reg u) i (ok u)).symm.trans
    ((Exact.same_distance s (reg u) i (ok u)).trans (contact_tv s (reg u) i (ok u)))

/-- The expected run bound is unconditional. The replay hit rate is
the three-pivot rate for an untouched honest presentation. -/
theorem one_show :
    Pr{let z ← T}[Y z] = A ∧
    D = Pr{let z ← T}[H z] ∧
    Pr{let z ← T}[Y z ∧ G z] = (A - D) * E ∧
    completeRuns T (fun z => counter z.2.2) ≤ 4 * A ∧
    (∀ u p, IsQueryBoundP ((reg u).replayHolder P p)
      (fun a => a.isRight = true) 1) := by
  have h := loss draw reg s i ok
  exact ⟨acceptance draw reg s i ok,h,
    by rw [h]; exact successes draw reg s i ok,work draw reg s i ok,
    fun u => (reg u).replay_calls P⟩

end DeviceBinding.SharpDate.Profile
