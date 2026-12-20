-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpSetupNonce
import DeviceBinding.SharpReplayNonceContactLive
import DeviceBinding.SharpHonestSampleCost

/-! Sample the registration before key generation in the actual one-call
holder experiment. The same registration is retained through signing,
the two stop paths, all three reads and recovery. No visibility of the
private issuance log is required for the presentation comparison. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {I Raw : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (s : Scope) (i j : Inputs Raw)

abbrev Trace (Raw : Type) := Registration Raw × Run Raw

def accepted (z : Trace Raw) : Prop := AcceptedRun z.1 (plan s i) z.2
def delivered (z : Trace Raw) : Prop := ReturnedRun z.1 (plan s i) z.2
def touched (z : Trace Raw) : Prop := Touched z.1 (plan s i) z.2

def admitted : Prop :=
  ∀ u p, (reg u).Installed p → good s (reg u) i p

variable [DecidableEq Address]

noncomputable def live : ProbComp (Trace Raw) :=
  Sample.Setup.joint draw reg (fun R => R.sampled (R.replayHolder (plan s i)))

local notation "P" => plan s i
local notation "T" => live draw reg s i
local notation "A" => (1 - Honest.fee)^3
local notation "E" => Replay.HonestRun.hitRate
local notation "Y" => accepted s i
local notation "G" => delivered s i
local notation "H" => touched s i

theorem original :
    (fun z => (z.1,z.2.1,(attachReplay z.2.2).1)) <$> T =ᵈ
      Sample.Setup.joint draw reg (fun R =>
        (fun z => (z.1,attach z.2)) <$> R.sampled (R.holderClient P)) := by
  rw [live,Sample.Setup.joint,map_bind,Sample.Setup.joint]
  apply EvalDistEq.bind_right
  intro u
  have eq := ((reg u).sampled_replay_original P).map (Prod.mk (reg u))
  rw [Functor.map_map] at eq ⊢
  exact eq

variable (ok : admitted reg s i)
include ok

theorem acceptance : Pr{let z ← T}[Y z] = A := by
  rw [live,Sample.Setup.joint,prEvent_bind_eq_tsum]
  have each (u : I) : Pr{let z ← (reg u).sampled ((reg u).replayHolder P)}[
      AcceptedRun (reg u) P z] = A := (reg u).sampled_replay_exact P (ok u)
  simp only [prEvent_map,accepted,each]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

theorem contact_accepts {z} (hz : z ∈ support T) (hit : H z) : Y z := by
  rw [live,Sample.Setup.joint,mem_support_bind_iff] at hz
  obtain ⟨u,_,h⟩ := hz
  rw [support_map] at h
  obtain ⟨v,hv,rfl⟩ := h
  exact touched_accepts (reg u) P (ok u) hv hit

theorem successes :
    Pr{let z ← T}[Y z ∧ G z] = (A - Pr{let z ← T}[H z]) * E := by
  have mass := prEvent_eq_prEvent_and_add_prEvent_and_not T Y H
  have sub : Pr{let z ← T}[Y z ∧ H z] = Pr{let z ← T}[H z] :=
    prEvent_congr_of_support _ _ _ (fun z hz =>
      ⟨And.right,fun hit => ⟨contact_accepts draw reg s i ok hz hit,hit⟩⟩)
  rw [sub] at mass
  rw [← acceptance draw reg s i ok,mass,ENNReal.add_sub_cancel_left (prEvent_ne_top _)]
  rw [live,Sample.Setup.joint]
  apply scale_bind
  intro u
  rw [prEvent_map,prEvent_map]
  exact exact_releases (reg u) P (ok u)

theorem work :
    completeRuns T (fun z => counter z.2.2) ≤ 4 * A := by
  rw [live,Sample.Setup.joint]
  apply completeRuns_average
  intro u
  rw [completeRuns_map]
  exact (reg u).sampled_prior_budget P (ok u)

theorem contact_bound (m : ℕ)
    (size : ∀ u p, (reg u).Installed p → CacheSize (s.prior p) m)
    (law : ∀ u p, (reg u).Installed p → s.nonce p =ᵈ
      (Replay.nonce32 <$> ($ᵗ Replay.Nonce32))) :
    Pr{let z ← T}[H z] ≤ (m : ℝ≥0∞) / (2^256 * (blsOrder : ℝ≥0∞)^3) := by
  rw [live,Sample.Setup.joint]
  refine prEvent_bind_le_of_forall_le _ _ _ fun u => ?_
  rw [prEvent_map]
  exact (nonce32_contact s (reg u) i (ok u) m (size u) (law u)).2

end DeviceBinding.SharpDate.Profile
