-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeCounted
import Socket.Credential.Erasure

/-! The same public simulation followed by the release-based prediction
has exactly the original distance even when the true replay count is
revealed. The count is for the analysis with three further runs. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session MeasureTheory
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- Include the entire exceptional event in the projected test. This
does not increase its probability on a law avoiding the event. -/
private theorem extend_test {X Y : Type} (P Q : ProbComp X) (U : ProbComp Y)
    (f : Y → X) (g : X → Y) (exception : X → Prop)
    (proj : f <$> U =ᵈ P)
    (safe : ∀ x ∈ support Q, ¬exception x)
    (agree : ∀ y ∈ support U, ¬exception (f y) → y = g (f y)) :
    tv U (g <$> Q) ≤ tv P Q := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace Y := ⊤
  have up (B : Y → Prop) :
      Pr{let y ← U}[B y] ≤ Pr{let y ← g <$> Q}[B y] + tv P Q := by
    let E := fun x => exception x ∨ B (g x)
    have H := measure_absDiff_apply_le_measureETVDist P Q
      (s := {x | E x}) MeasurableSet.of_discrete
    rw [← prEvent_eq_evalDist_of_discrete _ E,← prEvent_eq_evalDist_of_discrete _ E] at H
    have right : Pr{let x ← Q}[E x] = Pr{let y ← g <$> Q}[B y] := by
      rw [prEvent_map]
      exact prEvent_congr_of_support _ _ _ (fun x hx => or_iff_right (safe x hx))
    rw [← right]
    refine le_trans ?_ (ENNReal.absDiff_le_iff.mp H).1
    rw [← proj.prEvent_eq,prEvent_map]
    apply prEvent_mono_of_support
    intro y hy hb
    by_cases hit : exception (f y)
    · exact Or.inl hit
    · exact Or.inr ((congrArg B (agree y hy hit)).mp hb)
  refine iSup_le fun S => ?_
  apply ENNReal.absDiff_le_iff.mpr
  have left := up (· ∈ S.1)
  have right := byComplement (g <$> Q) U (· ∈ S.1) (tv P Q) (up _)
  rw [prEvent_eq_evalDist_of_discrete,prEvent_eq_evalDist_of_discrete] at left right
  exact ⟨left,right⟩

variable {Raw : Type}
private theorem public_event (r : Profile.Rules) (a : List FieldWord × Honest.Table)
    (R : Registration Raw) (k : BLSScalarˣ) (z : BLSScalar × Published)
    (prior : z.2.initial = a.2) :
    contactBit r.hash (a,R,k,z) ↔
      Privacy.Exact.detected (Profile.Prefix.scope r a.2) z.2 := by
  change _ ↔ Privacy.Exact.contact z.2.params z.2.request r.hash z.2.initial z.2.outcome
  rw [prior]
  cases h : z.2.outcome.1 <;> cases u : z.2.outcome.2.1.1 <;>
    simp [contactBit,Privacy.Exact.contact,Privacy.Occupied,h,u]

variable [DecidableEq Address] (R : Registration Raw) (r : Profile.Rules)
    (i : Inputs Raw) (dummy : Packet) (path : Profile.Lookups.ListAt)

local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Read" => Profile.Lookups.read path
local notation "Sim" => Profile.AfterKey.publicView Draw Regs Read r
local notation "View" => view R r i dummy path
local notation "Count" => countedView R r i dummy path
local notation "Hit" => Sample.Recorded.hits Draw Regs V

variable (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)
include ok

theorem simulator_cold {v : Ordinary Raw} (hv : v ∈ support Sim) :
    ¬contactBit r.hash v := by
  rw [Profile.AfterKey.publicView,Profile.AfterKey.after,pure_bind,mem_support_bind_iff] at hv
  obtain ⟨k,_,ha⟩ := hv
  rw [mem_support_bind_iff] at ha
  obtain ⟨a,_,hz⟩ := ha
  rw [support_map] at hz
  obtain ⟨z,ht,rfl⟩ := hz
  let s := Profile.Prefix.scope r a.2
  have never := (Privacy.Exact.coin_key s R i k (ok () _ (R.installed k))).never
  have prior : z.2.initial = a.2 := by
    rw [coinSimAt,support_map] at ht
    obtain ⟨_,_,rfl⟩ := ht
    rfl
  exact mt (public_event r a R k z prior).mp ((prEvent_eq_zero_iff _ _).mp never z ht)

theorem counted_sim (q : ℕ) (bound : ∀ p, (path p).length ≤ q) :
    tv Count (predict <$> Sim) = Hit := by
  let event := fun z : Ordinary Raw × ℕ => contactBit r.hash z.1 = true
  have no := fun v hv => simulator_cold R r i path ok (v := v) hv
  have law : Privacy.Exact.Charge event Count (predict <$> Sim) := by
    constructor
    · rw [show Pr{let z ← Count}[event z] = Hit from counted_hit R r i dummy path ok,
        hit_distance R r i dummy path ok q bound]
      refine extend_test View Sim Count Prod.fst predict (fun v => contactBit r.hash v)
        (forget_count R r i dummy path) no ?_
      intro y hy cold
      rw [countedView,support_map] at hy
      obtain ⟨z,hz,rfl⟩ := hy
      exact off_contact R r i dummy path ok hz cold
    · rw [prEvent_map,prEvent_eq_zero_iff]
      exact fun v hv => no v hv
  exact law.exact_tv.trans (counted_hit R r i dummy path ok)

theorem counted_sim_empty :
    countedView R r i dummy (fun _ => []) =ᵈ
      predict <$> Profile.AfterKey.publicView Draw Regs (Profile.Lookups.read (fun _ => [])) r := by
  have h := installed R r i dummy (fun _ => []) ok 0 0 (some 3) (fun _ => le_rfl) (by simp)
  apply eq_of_zero
  rw [counted_sim R r i dummy (fun _ => []) ok 0 (fun _ => le_rfl),h.distance]
  exact h.prior.trans (by simp [NonceContact.fee32])

end DeviceBinding.SharpDate.Bridge
