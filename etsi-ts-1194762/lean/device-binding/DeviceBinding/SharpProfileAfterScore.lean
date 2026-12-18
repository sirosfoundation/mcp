-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileAfterLoss

/-! Accounting for a complete signing trial with an earlier public
lookup. Refusals and stopped presentations remain in the distribution. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace AfterKey

variable {Raw I H T : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (read : Parameters → ProbComp (H × Table)) (coins : ProbComp T)
    (prepare : T → Parameters → H × Table)

    (r : Rules) (i : Inputs Raw) [DecidableEq Address]
local notation "S" => scope r prepare
local notation "U" => Prefix.scope r
local notation "W" => runs draw reg read r i
local notation "Real" => realView draw reg read r i
local notation "Sim" => publicView draw reg read r
local notation "D" => tv Real Sim
local notation "Hot" => Prefix.contact r i
local notation "Y" => Prefix.accepts r i
local notation "G" => Prefix.returns r i
local notation "A" => (1 - Honest.fee)^3
local notation "E" => Replay.HonestRun.hitRate
variable (law : ∀ p, read p =ᵈ (fun t => prepare t p) <$> coins)
    (ok : admitted reg (Prefix.scope r (fun _ => none)) i)
include law ok

theorem supported {z : Prefix.Trial H Raw} (hz : z ∈ support W) :
    counter z.2.2.2 ≤ 4 ∧ attributed (U z.1.2) i z.2 ∧ (Hot z → Y z) := by
  rw [support_eq_of_evalDistEq (run_law draw reg read coins prepare r i law),
    mem_support_bind_iff] at hz
  obtain ⟨t,_,h⟩ := hz
  rw [support_map] at h
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨cost,facts⟩ := Capped.support_law draw reg (S t) i ok hx
  refine ⟨cost,facts,?_⟩
  rw [support_eq_of_evalDistEq (Capped.clip_law draw reg (S t) i ok),support_map] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact contact_accepts draw reg (S t) i ok (z := y) hy

theorem accept_mass : Pr{let z ← W}[Y z] = A := by
  have each (t : T) : Pr{let z ← retain prepare t <$> Capped.play draw reg (S t) i}[Y z] =
      A := by
    rw [prEvent_map]
    exact (Capped.one_show draw reg (S t) i ok).2.2.1
  rw [(run_law draw reg read coins prepare r i law).prEvent_eq,prEvent_bind_eq_tsum]
  simp only [each]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

theorem return_mass : Pr{let z ← W}[Y z ∧ G z] = (A - D) * E := by
  have mass := prEvent_eq_prEvent_and_add_prEvent_and_not W Y Hot
  have sub : Pr{let z ← W}[Y z ∧ Hot z] = Pr{let z ← W}[Hot z] :=
    prEvent_congr_of_support _ _ _ (fun z hz =>
      ⟨And.right,fun hit => ⟨(supported draw reg read coins prepare r i law ok hz).2.2 hit,hit⟩⟩)
  rw [sub] at mass
  rw [exact_loss draw reg read coins prepare r i law ok,
    ← accept_mass draw reg read coins prepare r i law ok,mass,
    ENNReal.add_sub_cancel_left (prEvent_ne_top _)]
  rw [(run_law draw reg read coins prepare r i law).prEvent_eq,
    (run_law draw reg read coins prepare r i law).prEvent_eq]
  apply scale_bind
  intro t
  have eq := Capped.clip_law draw reg (S t) i ok
  rw [prEvent_map,prEvent_map,eq.prEvent_eq,eq.prEvent_eq,prEvent_map,prEvent_map]
  change Pr{let z ← live draw reg (S t) i}[
      accepted (S t) i z ∧ delivered (S t) i z] = _
  rw [live,Sample.Setup.joint]
  apply scale_bind
  intro u
  rw [prEvent_map,prEvent_map]
  exact exact_releases (reg u) (plan (S t) i) (ok u)

end AfterKey

end DeviceBinding.SharpDate.Profile
