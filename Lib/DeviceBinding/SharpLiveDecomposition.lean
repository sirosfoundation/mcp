-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpLiveLaw
import DeviceBinding.SharpLiveSampled
import DeviceBinding.SharpHonestLiveFour

/-! Exact unconditional recovery from a sampled issuer and one request.
A release, its actual old-cell contact and its actual recovered report
are all scored on the same baseline. -/

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest OracleComp OracleSpec ENNReal
open Honest.Online
variable {Raw : Type} (R : Registration Raw) (plan : Plan Raw)

def Touched (z : Run Raw) : Prop :=
  let p := R.parameters z.1
  Contact p (plan.range p) plan.hash z.1 (plan.prior p) (attachReplay z.2).1

variable [DecidableEq Address]
local notation "T" => R.sampled (R.replayHolder plan)
local notation "Y" => AcceptedRun R plan
local notation "G" => ReturnedRun R plan
local notation "H" => Touched R plan
local notation "rate" => Replay.HonestRun.hitRate

variable (coverage : ∀ p, R.Installed p → R.Covered plan p)
include coverage

theorem touched_accepts {z} (hz : z ∈ support T) (hit : H z) : Y z := by
  have act := R.sampled_replay_reads plan hz
  have mem : (z.1,attachReplay z.2) ∈ support ((fun u => (u.1,attachReplay u.2)) <$> T) := by
    rw [support_map]
    exact ⟨z,hz,rfl⟩
  rw [R.sampled_replay,mem_support_bind_iff] at mem
  obtain ⟨k,_,step⟩ := mem
  rw [support_map] at step
  obtain ⟨y,hy,eq⟩ := step
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  let p := R.parameters z.1
  simp only [Registration.monitoredAt,monitored,support_map] at hy
  obtain ⟨v,hv⟩ := coverage _ (R.installed z.1)
  obtain ⟨u,hu,eq⟩ := hy
  have pass := release_success p (plan.range p) plan.hash R.cyclic z.1 (R.policy p)
    (plan.raw p) (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p)
    v (R.setup z.1) hv hu
  rw [eq] at pass
  apply pass.mp
  intro stopped
  have no := act.2.1.mp stopped
  change Privacy.Exact.contact p (plan.range p) plan.hash (plan.prior p)
    (Privacy.view p (plan.range p) plan.hash z.1 (attachReplay z.2).1) at hit
  simp only [Privacy.Exact.contact,Privacy.view,no] at hit
  cases hx : (attachReplay z.2).1.nonce <;> rw [hx] at hit <;> exact hit

theorem exact_releases :
    Pr{let z ← T}[Y z ∧ G z] = Pr{let z ← T}[Y z ∧ ¬ H z] * rate := by
  unfold Registration.sampled
  apply scale_bind
  intro k
  rw [prEvent_map,prEvent_map]
  let p := R.parameters k
  obtain ⟨v,hv⟩ := coverage _ (R.installed k)
  exact exact_online p (plan.range p) plan.hash R.cyclic k (R.policy p)
    (plan.raw p) (plan.point p) (plan.holder p) (plan.nonce p) (plan.prior p)
    v (R.setup k) hv

theorem sampled_recovery :
    Pr{let z ← T}[Y z ∧ G z] =
      ((1 - Honest.fee)^3 - Pr{let z ← T}[H z]) * rate := by
  have acc : Pr{let z ← T}[Y z] = (1 - Honest.fee)^3 :=
    R.sampled_replay_exact plan coverage
  have eq := prEvent_eq_prEvent_and_add_prEvent_and_not T Y H
  have first : Pr{let z ← T}[Y z ∧ H z] = Pr{let z ← T}[H z] :=
    prEvent_congr_of_support _ _ _ (fun z hz =>
      ⟨And.right,fun hit => ⟨touched_accepts R plan coverage hz hit,hit⟩⟩)
  rw [first] at eq
  rw [exact_releases R plan coverage,← acc,eq,ENNReal.add_sub_cancel_left (prEvent_ne_top _)]

end DeviceBinding.SharpDate.Keyed.Live
