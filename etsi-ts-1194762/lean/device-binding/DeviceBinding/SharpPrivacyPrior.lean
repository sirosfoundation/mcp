-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyContact

/-! One presentation against an arbitrary initial cache. The simulator
retains pre-existing replies and suppresses a packet on contact. The
real wallet always uses the actual stored replies. The shared censor
law charges one contact even for two different held credentials. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential)
    (start : Honest.Table) {x : BLSScalar}

local notation "Bad" => collision p d n hash start

def suppress (z : Observation) : Observation :=
  if Bad z then (z.1,none,start) else z

theorem censor_suppress :
    censor Bad ∘ (suppress p d n hash start ∘ restore start) =
      censor Bad ∘ restore start := by
  funext z
  let y := restore start z
  change censor Bad (suppress p d n hash start y) = censor Bad y
  by_cases h : Bad y
  · have h' : Bad (y.1,none,start) := ⟨h.1,True.intro⟩
    rw [suppress,ite_eq_left h]
    simp only [censor,ite_eq_left h,ite_eq_left h']
  rw [suppress,ite_eq_right h]

theorem preserves (z : Observation) :
    Honest.Preserves start (suppress p d n hash start (restore start z)).2.2 := by
  intro j a h
  unfold suppress
  split
  · exact h
  · simp only [restore,merge,h]

variable [DecidableEq Address]

local notation "Actual" => withFront p d n hash cyclic w start
local notation "Empty" => simulateFront p d n hash cyclic (fun _ => none)

/-- The simulation has no eligible credential, private commitment
opening, or secret key as input. A hit stops this simulator only. -/
noncomputable def afterPrior : ProbComp Observation :=
  (suppress p d n hash start ∘ restore start) <$> Empty

theorem after_preserves {z : Observation}
    (h : z ∈ support (afterPrior p d n hash cyclic start)) : Honest.Preserves start z.2.2 := by
  rw [afterPrior,support_map] at h
  obtain ⟨v,_,rfl⟩ := h
  exact preserves p d n hash start v

theorem prior_law (issued : Issued p w x)
    (lo : d.lo ≤ w.value.val) (hi : w.value.val ≤ d.hi) :
    censor Bad <$> Actual =ᵈ censor Bad <$> afterPrior p d n hash cyclic start := by
  rw [afterPrior,Functor.map_map]
  change censor Bad <$> Actual =ᵈ
    (censor Bad ∘ (suppress p d n hash start ∘ restore start)) <$> Empty
  rw [censor_suppress]
  exact (censored p d n hash cyclic w start).trans
    ((withFront_law p d n hash cyclic w _ issued lo hi
      (empty_clear p d n hash cyclic w)).map _)

theorem prior_cost (issued : Issued p w x)
    (lo : d.lo ≤ w.value.val) (hi : w.value.val ≤ d.hi) :
    tv Actual (afterPrior p d n hash cyclic start) ≤ Pr{let r ← Honest.draws d}[Hit p d n hash cyclic w start r] :=
  (tv_of_censor Bad (prior_law p d n hash cyclic w start issued lo hi)).trans
    (hit_probability p d n hash cyclic w start).le

theorem prior_two_cost (other : Credential) (issued : Issued p w x)
    (lo : d.lo ≤ w.value.val) (hi : w.value.val ≤ d.hi)
    (issued' : Issued p other x) (lo' : d.lo ≤ other.value.val) (hi' : other.value.val ≤ d.hi) :
    tv Actual (withFront p d n hash cyclic other start) ≤ Pr{let r ← Honest.draws d}[Hit p d n hash cyclic w start r] := by
  have E := (prior_law p d n hash cyclic w start issued lo hi).trans
    (prior_law p d n hash cyclic other start issued' lo' hi').symm
  exact (tv_of_censor Bad E).trans (hit_probability p d n hash cyclic w start).le

/-- Only the simulation can produce an enabled presentation with no
packet. The marker is visible when the preparation is observed. -/
def marker (z : Observation) : Prop :=
  enabled z.1.points = true ∧ z.2.1 = none

theorem marker_real : Pr{let z ← Actual}[marker z] = 0 := by
  rw [prEvent_eq_zero_iff]
  intro z hz
  simp only [withFront,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨r,_,y,hy,rfl⟩ := hz
  rintro ⟨go,abort⟩
  have e := (Honest.read_support p d n hash cyclic w r start hy).2.2
  have pass : Honest.keep p w r.t r.rho = true := go
  rw [ite_eq_left pass] at e
  exact Option.some_ne_none _ ((e.2 _ (Honest.total_extends y.2)).symm.trans abort)

omit [DecidableEq Address] in
theorem marker_sim (z : Observation) :
    marker (suppress p d n hash start z) ↔ Bad z := by
  unfold suppress
  split
  next h => exact ⟨fun _ => h,fun _ => ⟨h.1,rfl⟩⟩
  next h =>
    refine ⟨?_,fun e => (h e).elim⟩
    rintro ⟨pass,aborted⟩
    unfold collision
    rw [aborted]
    exact ⟨pass,trivial⟩

theorem marker_mass (issued : Issued p w x)
    (lo : d.lo ≤ w.value.val) (hi : w.value.val ≤ d.hi) :
    Pr{let z ← afterPrior p d n hash cyclic start}[marker z] = Pr{let r ← Honest.draws d}[Hit p d n hash cyclic w start r] := by
  have E := (censor_law Bad (prior_law p d n hash cyclic w start issued lo hi)).1
  rw [hit_probability] at E
  refine Eq.trans ?_ E.symm
  rw [afterPrior,prEvent_map,prEvent_map]
  apply prEvent_congr
  intro z
  change marker (suppress p d n hash start (restore start z)) ↔
    Bad (suppress p d n hash start (restore start z))
  rw [marker_sim]
  unfold suppress
  split
  next h => exact ⟨fun _ => ⟨h.1,trivial⟩,fun _ => h⟩
  next => rfl

theorem exact_prior (issued : Issued p w x)
    (lo : d.lo ≤ w.value.val) (hi : w.value.val ≤ d.hi) :
    tv Actual (afterPrior p d n hash cyclic start) = Pr{let r ← Honest.draws d}[Hit p d n hash cyclic w start r] := by
  let : MeasurableSpace Observation := ⊤
  refine le_antisymm (prior_cost p d n hash cyclic w start issued lo hi) ?_
  have h := measure_absDiff_apply_le_measureETVDist Actual
    (afterPrior p d n hash cyclic start) (s := {z | marker z}) MeasurableSet.of_discrete
  rw [← prEvent_eq_evalDist_of_discrete _ marker,
    ← prEvent_eq_evalDist_of_discrete _ marker,marker_real,
    marker_mass p d n hash cyclic w start issued lo hi] at h
  simpa [tv] using h

end DeviceBinding.SharpDate.Privacy
