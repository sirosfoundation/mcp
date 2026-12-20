-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyReplay

/-! A public event witnessing exactly the distance to the simulator.
The event checks release and old cache occupancy without seeing the
preparation, blinding, signing key or issuer log. It is false on refusal
and on every wallet abort. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Trial Table Setup Admissible)

namespace Exact

structure Charge {A : Type} (event : A → Prop) (left right : ProbComp A) : Prop where
  bound : tv left right ≤ Pr{let z ← left}[event z]
  never : Pr{let z ← right}[event z] = 0

namespace Charge

variable {A B : Type} {test : A → Prop} {X Y : ProbComp A}

theorem exact_tv (h : Charge test X Y) : tv X Y = Pr{let z ← X}[test z] := by
  let : MeasurableSpace A := ⊤
  refine le_antisymm h.bound ?_
  have H := measure_absDiff_apply_le_measureETVDist X Y
    (s := {z | test z}) MeasurableSet.of_discrete
  rw [← prEvent_eq_evalDist_of_discrete _ test,
    ← prEvent_eq_evalDist_of_discrete _ test,h.never] at H
  simpa [tv] using H

theorem post (h : Charge test X Y) (f : A → B) (event : B → Prop)
    (match_event : ∀ a, event (f a) ↔ test a) :
    Charge event (f <$> X) (f <$> Y) := by
  constructor
  · rw [prEvent_map,prEvent_congr _ _ _ match_event]
    exact (Independent.distance_map f X Y).trans h.bound
  · rw [prEvent_map,prEvent_congr _ _ _ match_event,h.never]

theorem bind (src : ProbComp B) (f g : B → ProbComp A)
    (h : ∀ b, Charge test (f b) (g b)) :
    Charge test (src >>= f) (src >>= g) := by
  let : MeasurableSpace B := ⊤
  constructor
  · have H := weighted src src f g (fun b => Pr{let z ← f b}[test z])
      (fun b _ => (h b).bound)
    rw [same,zero_add] at H
    rw [prEvent_bind_eq_lintegral_of_discrete]
    exact H
  · rw [prEvent_bind_eq_tsum]
    simp only [fun b => (h b).never,mul_zero,tsum_zero]

theorem right_law {Z : ProbComp A} (h : Charge test X Y) (law : Y =ᵈ Z) :
    Charge test X Z := by
  let : MeasurableSpace A := ⊤
  exact ⟨Eq.trans_le (measureETVDist_congr EvalDistEq.rfl law.symm) h.bound,
    (law.symm.prEvent_eq test).trans h.never⟩

end Charge

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (x : BLSScalar) (start : Table)

def contact (z : PublicTrial) : Prop :=
  match z.1,z.2.1.1 with
  | some a,some o => Occupied start (Honest.readQueries p d a hash o)
  | _,_ => False

local notation "Event" => contact p d hash start
local notation "Bad" => collision p d n hash start

theorem release (z : Full) :
    Event (released n z) ↔
      ∃ o, z.1.2.1 = some o ∧ Occupied start (keys p d n hash o) := by
  unfold contact released
  cases z.1.2.1 <;> simp only [keys_agree,reduceCtorEq,false_and,exists_false,
    Option.some.injEq]
  exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩

variable [DecidableEq Address]

theorem on_wallet {z : Observation} (h : z ∈ support (withFront p d n hash cyclic w start)) :
    Event (released n (scored p d n hash x z)) ↔ Bad z := by
  simp only [withFront,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨r,_,y,hy,rfl⟩ := h
  rw [release]
  have result := (Honest.read_support p d n hash cyclic w r start hy).2.2
  split at result
  next pass =>
    have on : enabled (preparation p d n hash w r).points = true := pass
    have eq := result.2 _ (Honest.total_extends y.2)
    change (∃ o, y.1 = some o ∧ Occupied start (keys p d n hash o)) ↔
      Bad (preparation p d n hash w r,y)
    simp only [collision,eq,on,Option.some.injEq,true_and]
    exact ⟨by rintro ⟨_,rfl,h⟩; exact h,fun h => ⟨_,rfl,h⟩⟩
  next fail =>
    have off : ¬enabled (preparation p d n hash w r).points = true := fail
    subst y
    change (∃ o, none = some o ∧ Occupied start (keys p d n hash o)) ↔
      Bad (preparation p d n hash w r,none,start)
    simp only [collision,off,false_and,reduceCtorEq,exists_false]

theorem contact_mass :
    Pr{let z ← released n <$> observed p d n hash cyclic w x start}[Event z] =
      Pr{let r ← Honest.draws d}[Hit p d n hash cyclic w start r] := by
  rw [observed,prEvent_map,prEvent_map,← hit_probability p d n hash cyclic w start]
  apply prEvent_congr_of_support
  exact fun _ h => on_wallet p d n hash cyclic w x start h

theorem no_contact (ok : Honest.Ready p d w x) :
    Pr{let z ← released n <$> priorFull p d n hash cyclic start}[Event z] = 0 := by
  rw [priorFull,prEvent_map,prEvent_map,prEvent_eq_zero_iff]
  intro z hz hit
  have some := (release p d n hash start (reported z)).mp hit
  obtain ⟨o,ho,_⟩ := some
  change z.2.1 = some o at ho
  have actual : z ∈ support (withFront p d n hash cyclic w start) := by
    rcases after_origin p d n hash cyclic w x start ok hz with h | h
    · exact h
    · exact (Option.some_ne_none o (ho.symm.trans h.1.2)).elim
  have bad := (on_wallet p d n hash cyclic w x start actual).mp hit
  rw [afterPrior,support_map] at hz
  obtain ⟨t,_,rfl⟩ := hz
  change Bad (suppress p d n hash start (restore start t)) at bad
  change (suppress p d n hash start (restore start t)).2.1 = some o at ho
  unfold suppress at ho bad
  split at ho
  · cases ho
  next safe =>
    rw [ite_eq_right safe] at bad
    exact safe bad

theorem wallet (ok : Honest.Ready p d w x) :
    Charge Event (released n <$> observed p d n hash cyclic w x start)
      (released n <$> priorFull p d n hash cyclic start) := by
  refine ⟨?_,no_contact p d n hash cyclic w x start ok⟩
  rw [contact_mass]
  exact (Independent.distance_map (released n) _ _).trans_eq
    (prior_full_cost p d n hash cyclic w x start ok)

end Exact

end DeviceBinding.SharpDate.Privacy
