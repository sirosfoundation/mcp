-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPriorAudit
import DeviceBinding.SharpCommonReplayRate
import DeviceBinding.SharpReplayPriorCap
import DeviceBinding.SharpReplayReachable

/-! One audited wallet from a fixed prior. The probability of a returned
sibling triple is priced by the observable event of releasing a packet
with three previously empty cells. Guard stops and old reads remain
in the distribution. No restriction is imposed on the old replies. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Replay.HonestRun (hitRate)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) [DecidableEq Address] (initial : Table)

def Fresh (z : Privacy.Observation) : Prop :=
  ∃ o, z.2.1 = some o ∧ ∀ j, initial (Replay.key p d n hash o j) = none

variable (x : BLSScalar) (ready : Ready p d w x)
include ready

local notation "At" => auditAt p d n hash cyclic w initial
local notation "Run" => audited p d n hash cyclic w initial
local notation "P" => Replay.threeCalls p d n hash cyclic w
local notation "Q" => queries p d n hash cyclic w
local notation "F" => Fresh p d n hash initial

theorem fresh_iff (r : Draw d) {z} (hz : z ∈ support (At r)) :
    F z.1 ↔ keep p w r.t r.rho = true ∧ ∀ j, initial (Q r j) = none := by
  by_cases go : keep p w r.t r.rho = true
  · rw [auditAt,ite_eq_left go,support_map] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    have org : y.1.1 ∈ support (Replay.original p d n hash initial (P r)) := by
      rw [← support_eq_of_evalDistEq (Replay.capped_original p d n hash initial (P r) 3 3
        (Replay.three_budget p d n hash cyclic w r)),support_map]
      exact ⟨y,hy,rfl⟩
    have eq := (Replay.original_pass p d n hash cyclic w r initial x
      (eligible p d w x r ready go) org).2
    have addresses : Replay.key p d n hash y.1.1.1 = Q r := by
      rw [eq,Replay.respond_key]
    simp [Fresh,restore,addresses,go]
  · rw [auditAt,ite_eq_right go,support_pure,Set.mem_singleton_iff] at hz
    subst z
    simp [Fresh,go]

theorem auditAt_rate (r : Draw d) :
    Pr{let z ← At r}[HasSiblings z] = Pr{let z ← At r}[F z.1] * hitRate := by
  by_cases go : keep p w r.t r.rho = true
  · have ok := eligible p d w x r ready go
    by_cases clear : ∀ j, initial (Q r j) = none
    · have full : Pr{let z ← At r}[F z.1] = 1 :=
        prEvent_eq_one_of_forall_mem_support _ _ (fun z hz =>
          (fresh_iff p d n hash cyclic w initial x ready r hz).mpr ⟨go,clear⟩)
      rw [full,one_mul]
      have base := Common.auditAt_rate p d n hash cyclic w x ready r
      simp only [Common.auditAt,ite_eq_left go,prEvent_map] at base
      simp only [auditAt,ite_eq_left go,prEvent_map]
      rw [(Replay.HonestRun.prior_clipped p d n hash cyclic w r initial x ok).prEvent_eq,
        prEvent_map,trial_fresh p d n hash cyclic w r initial clear]
      rw [(Replay.HonestRun.four_capped p d n hash cyclic w r x ok).prEvent_eq] at base
      exact base
    · have off : Pr{let z ← At r}[F z.1] = 0 := by
        rw [prEvent_eq_zero_iff]
        intro z hz fresh
        exact clear ((fresh_iff p d n hash cyclic w initial x ready r hz).mp fresh).2
      rw [off,zero_mul]
      obtain ⟨j,hj⟩ := not_forall.mp clear
      simp only [auditAt,ite_eq_left go,prEvent_map]
      rw [(Replay.HonestRun.prior_clipped p d n hash cyclic w r initial x ok).prEvent_eq,
        prEvent_map,prEvent_eq_zero_iff]
      rintro y hy ⟨u,hu,got⟩
      have eq : y.1 = u := Option.some.inj hu
      subst u
      exact got (occupied_none p d n hash cyclic w r initial j hj hy)
  · simp [auditAt,go,HasSiblings,Fresh]

theorem audit_only_rate :
    Pr{let z ← Run}[HasSiblings z] = Pr{let z ← Run}[F z.1] * hitRate := by
  rw [audited,prEvent_bind_eq_tsum,prEvent_bind_eq_tsum,← ENNReal.tsum_mul_right]
  refine tsum_congr fun r => ?_
  rw [auditAt_rate p d n hash cyclic w initial x ready r,mul_assoc]

theorem audited_rate :
    Pr{let z ← Run}[HasSiblings z] =
      Pr{let z ← Privacy.withFront p d n hash cyclic w initial}[F z] * hitRate := by
  rw [← (audited_project p d n hash cyclic w initial).prEvent_eq,prEvent_map]
  exact audit_only_rate p d n hash cyclic w initial x ready

theorem observed_rate :
    Pr{let z ← Run}[HasSiblings z] =
      Pr{let z ← Privacy.observed p d n hash cyclic w x initial}[F z.1] * hitRate := by
  rw [Privacy.observed,prEvent_map]
  exact audited_rate p d n hash cyclic w initial x ready

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
