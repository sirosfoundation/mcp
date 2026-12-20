-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileComposition

/-! Use the entire output of an initial public prefix. The observer
keeps the original table even if the signer refuses or the wallet
aborts. Only cache size on the support of the prefix is required.
Admissibility refers to raw holder data and is independent of the cache. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace Prefix

/-- A public prefix produces a visible reply history and a cache. Its
distribution is fixed before sampling the installation and issuer. -/
noncomputable def afterRead {H X : Type} (pre : ProbComp (H × Table))
    (f : Table → ProbComp X) : ProbComp ((H × Table) × X) := do
  let z ← pre
  Prod.mk z <$> f z.2

noncomputable def scope (r : Rules) (cache : Table) :=
  context r (fun _ => cache)

variable {I Raw H : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (i j : Inputs Raw) [DecidableEq Address] (pre : ProbComp (H × Table))

abbrev Trial (H Raw : Type) := (H × Table) × Trace Raw

noncomputable def runs : ProbComp (Trial H Raw) :=
  afterRead pre (fun t => live draw reg (scope r t) i)

def accepts (z : Trial H Raw) : Prop := accepted (scope r z.1.2) i z.2
def returns (z : Trial H Raw) : Prop := delivered (scope r z.1.2) i z.2
def contact (z : Trial H Raw) : Prop := touched (scope r z.1.2) i z.2

local notation "U" => scope r
local notation "T" => runs draw reg r i pre
local notation "A" => (1 - Honest.fee)^3
local notation "E" => Replay.HonestRun.hitRate
local notation "Y" => accepts r i
local notation "G" => returns r i
local notation "Hot" => contact r i

theorem cache {m : ℕ} (size : ∀ a ∈ support pre, CacheSize a.2 m)
    (ok : admitted reg (scope r (fun _ => none)) i) :
    Pr{let z ← T}[Hot z] ≤ NonceContact.fee32 m := by
  rw [runs,afterRead]
  apply prEvent_bind_le_of_support
  intro a ha
  rw [prEvent_map]
  exact contact_bound draw reg (U a.2) i ok m
    (fun _ _ _ => size a ha) (fun _ _ _ => EvalDistEq.rfl)

variable (ok : admitted reg (scope r (fun _ => none)) i)
include ok

theorem accept_mass : Pr{let z ← T}[Y z] = A := by
  have each (z : H × Table) :
      Pr{let t ← live draw reg (U z.2) i}[accepted (U z.2) i t] = A :=
    acceptance draw reg (U z.2) i ok
  rw [runs,afterRead,prEvent_bind_eq_tsum]
  simp only [prEvent_map,accepts,each]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

theorem contact_implies {z} (hz : z ∈ support T) (hit : Hot z) : Y z := by
  rw [runs,afterRead,mem_support_bind_iff] at hz
  obtain ⟨a,_,step⟩ := hz
  rw [support_map] at step
  obtain ⟨b,hb,rfl⟩ := step
  exact contact_accepts draw reg (U a.2) i ok hb hit

theorem return_mass :
    Pr{let z ← T}[Y z ∧ G z] = (A - Pr{let z ← T}[Hot z]) * E := by
  have mass := prEvent_eq_prEvent_and_add_prEvent_and_not T Y Hot
  have sub : Pr{let z ← T}[Y z ∧ Hot z] = Pr{let z ← T}[Hot z] :=
    prEvent_congr_of_support _ _ _ (fun z hz =>
      ⟨And.right,fun hit => ⟨contact_implies draw reg r i pre ok hz hit,hit⟩⟩)
  rw [sub] at mass
  rw [← accept_mass draw reg r i pre ok,mass,
    ENNReal.add_sub_cancel_left (prEvent_ne_top _)]
  rw [runs,afterRead]
  apply scale_bind
  intro a
  rw [prEvent_map,prEvent_map]
  change Pr{let z ← live draw reg (U a.2) i}[
      accepted (U a.2) i z ∧ delivered (U a.2) i z] = _
  rw [live,Sample.Setup.joint]
  apply scale_bind
  intro u
  rw [prEvent_map,prEvent_map]
  exact exact_releases (reg u) (plan (U a.2) i) (ok u)

theorem expected : completeRuns T (fun z => counter z.2.2.2) ≤ 4 * A := by
  rw [runs,afterRead]
  apply completeRuns_average
  intro a
  rw [completeRuns_map]
  exact work draw reg (U a.2) i ok

end Prefix

end DeviceBinding.SharpDate.Profile
