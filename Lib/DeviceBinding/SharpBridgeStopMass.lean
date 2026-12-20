-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeCharged

/-! The marker on the recorded trial is precisely a nonrelease.
It accounts for one extra scored run on either kind of stop, for
every replay limit. All rates refer to the unfiltered program. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type}
def marker (z : ScoredTrace Raw) : Prop := ¬ live z.2.2.1.2.2.2.1.1

variable [DecidableEq Address] (R : Registration Raw) (r : Profile.Rules)
    (i : Inputs Raw) (dummy : Packet) (path : Profile.Lookups.ListAt) (limit : Option ℕ)
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Read" => Profile.Lookups.read path
local notation "Runs" => Profile.AfterKey.runs Draw Regs Read r i
local notation "Exp" => Sample.Recorded.reference Draw Regs V
local notation "Whole" => Sample.Recorded.trials Draw Regs V 3 limit
local notation "A" => (1 - Honest.fee)^3

theorem extra_iff {z : ScoredTrace Raw} (hz : z ∈ support Whole) :
    z.2.2.2 = (monitor r z).2.2.2.1.2.2.2 + 1 ↔ marker z := by
  rw [charged R r i dummy path limit hz]
  by_cases on : live z.2.2.1.2.2.2.1.1 <;> simp [on,marker]

theorem refusal_marker {z : ScoredTrace Raw} (hz : z ∈ support Whole)
    (no : z.2.1.1.2 = none) : marker z := by
  have stop := refusal_charge R r i dummy path limit hz no
  exact (extra_iff R r i dummy path limit hz).mp (by rw [stop.1,stop.2.2.2])

theorem release_live {z : ScoredTrace Raw} (hz : z ∈ support Whole) :
    (strip (monitor r z)).2.2.2.result.1.isSome ↔ live z.2.2.1.2.2.2.1.1 := by
  cases h : z.2.1.1.2 with
  | none =>
    have off : ¬ live z.2.2.1.2.2.2.1.1 := refusal_marker R r i dummy path limit hz h
    simp [strip,monitor,payment,h,attachReplay,off]
  | some _ =>
    by_cases on : live z.2.2.1.2.2.2.1.1 <;>
      simp [strip,monitor,payment,h,attachReplay,captureOf,on,Honest.save,Honest.restore]

variable (q : ℕ) (bound : ∀ p, (path p).length ≤ q) (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)

include ok bound in
theorem marker_mass : Pr{let z ← Whole}[marker z] = 1 - A := by
  have priced := Profile.AfterKey.accept_mass Draw Regs Read (Profile.Lookups.tape q)
    (Profile.Lookups.prepare path) r i (Profile.Lookups.read_law path q bound) ok
  have accepted := (honest_acceptance R r i dummy path ok).trans priced
  rw [← (first_law R r i dummy path limit).prEvent_eq,prEvent_map] at accepted
  rw [← accepted,← prEvent_not_eq_one_sub]
  apply prEvent_congr_of_support
  intro z hz
  have hf : first z ∈ support Exp := by
    rw [← support_eq_of_evalDistEq (first_law R r i dummy path limit),support_map]
    exact ⟨z,hz,rfl⟩
  apply not_congr
  rw [← release_live R r i dummy path limit hz,monitor_original]
  exact (mapped_release_iff Draw Regs Read r i ok
    (in_wallet R r i dummy path ok hf)).trans (paired R r i dummy path hf).1.symm

include ok bound in
theorem extra_mass :
    Pr{let z ← Whole}[z.2.2.2 = (monitor r z).2.2.2.1.2.2.2 + 1] = 1 - A :=
  (prEvent_congr_of_support Whole _ _ (fun _ hz => extra_iff R r i dummy path limit hz)).trans
    (marker_mass R r i dummy path limit q bound ok)

omit [DecidableEq Address] in
private theorem average_rate {X Y : Type} (P : ProbComp X) (f : X → ProbComp Y)
    (test : Y → Prop) (rate : ℝ≥0∞) (law : ∀ x, Pr{let z ← f x}[test z] = rate) :
    Pr{let z ← P >>= f}[test z] = rate := by
  rw [prEvent_bind_eq_tsum]
  simp_rw [law]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

omit [DecidableEq Address] in
private theorem first_event {X Y : Type} (P : ProbComp X) (f : X → ProbComp Y)
    (test : Y → Prop) (g : X → Prop)
    (h : ∀ x, ∀ y ∈ support (f x), test y ↔ g x) :
    Pr{let y ← P >>= f}[test y] = Pr{let x ← P}[g x] := by
  classical
  rw [prEvent_bind_eq_tsum,prEvent_eq_tsum_ite P]
  apply tsum_congr
  intro x
  by_cases gx : g x
  · rw [ite_eq_left gx,prEvent_eq_one_of_forall_mem_support (f x) test
      (fun y hy => (h x y hy).mpr gx),mul_one]
  · rw [ite_eq_right gx,(prEvent_eq_zero_iff (f x) test).mpr
      (fun y hy t => gx ((h x y hy).mp t)),mul_zero]

include ok in
theorem refusal_mass : Pr{let z ← Whole}[z.2.1.1.2 = none] = Honest.fee := by
  have law := (first_law R r i dummy path limit).prEvent_eq (fun z => z.2.1.1.2 = none)
  rw [prEvent_map] at law
  refine law.trans ?_
  rw [Sample.Recorded.reference,Sample.Setup.joint,pure_bind,prEvent_map,Sample.Recorded.plain]
  apply average_rate
  intro k
  let p := R.parameters k
  have startEq := Honest.Online.ReadList.start_law path (Profile.Lookups.request i)
    p (k : BLSScalar) (R.policy p)
  change start p k (R.policy p) (V).client = _ at startEq
  rw [Sample.Recorded.originalAt,startEq,bind_assoc]
  apply average_rate
  rintro ⟨ws,prior⟩
  rw [bind_assoc]
  obtain ⟨v,hv⟩ := ok () _ (R.installed k)
  refine Eq.trans ?_ (Honest.issue_loss p (r.range p) k (R.policy p)
    (i.raw p) (i.point p) (i.holder p) v (R.setup k) hv)
  apply first_event
  intro e z hz
  rw [pure_bind,mem_support_bind_iff] at hz
  obtain ⟨n,_,ho⟩ := hz
  rw [support_map] at ho
  obtain ⟨_,_,rfl⟩ := ho
  exact Option.map_eq_none_iff

include ok bound in
theorem guard_mass :
    Pr{let z ← Whole}[marker z ∧ z.2.1.1.2.isSome] = (1 - A) - Honest.fee := by
  have refused : Pr{let z ← Whole}[marker z ∧ z.2.1.1.2 = none] = Honest.fee :=
    (prEvent_congr_of_support Whole _ (fun z => z.2.1.1.2 = none)
      (fun _ hz => and_iff_right_of_imp (refusal_marker R r i dummy path limit hz))).trans
      (refusal_mass R r i dummy path limit ok)
  have split := prEvent_eq_prEvent_and_add_prEvent_and_not Whole marker
    (fun z => z.2.1.1.2 = none)
  rw [← marker_mass R r i dummy path limit q bound ok,split,← refused,
    ENNReal.add_sub_cancel_left (prEvent_ne_top _)]
  exact prEvent_congr _ _ _ (fun _ => and_congr_right (fun _ => Option.isSome_iff_ne_none))

end DeviceBinding.SharpDate.Bridge
