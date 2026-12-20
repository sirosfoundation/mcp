-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AdaptiveSession

/-! # A common redaction law when the real experiment can itself abort

The auxiliary option distinguishes an erased outcome from an honest
abort. Mapping the auxiliary marker to an ordinary fallback is public
postprocessing. When that fallback is outside the erased event, the
distance to this simulator is exactly the erased mass. -/

namespace Socket.Credential.Session

open OracleComp OracleSpec ENNReal MeasureTheory

variable {A : Type} (bad : A → Prop) [DecidablePred bad]

def censor (x : A) : Option A := if bad x then none else some x

def defaultOn (a : A) (x : A) : A := (censor bad x).getD a

theorem censor_law {X Y : ProbComp A} (eq : censor bad <$> X =ᵈ censor bad <$> Y) :
    Pr{let z ← X}[bad z] = Pr{let z ← Y}[bad z] ∧
    ∀ p : A → Prop, Pr{let z ← X}[p z ∧ ¬ bad z] =
      Pr{let z ← Y}[p z ∧ ¬ bad z] := by
  constructor
  · have H := eq.prEvent_eq (· = none)
    have er (x : A) : censor bad x = none ↔ bad x := by
      by_cases h : bad x <;> simp [h,censor]
    simpa only [prEvent_map,er] using H
  intro p
  let test : Option A → Prop := fun v => ∃ a : A, v = some a ∧ p a
  have E (a : A) : test (censor bad a) ↔ p a ∧ ¬bad a := by
    by_cases h : bad a <;> simp [test,h,censor]
  simpa only [prEvent_map,E] using eq.prEvent_eq test

theorem tv_of_censor {X Y : ProbComp A} (eq : censor bad <$> X =ᵈ censor bad <$> Y) :
    tv X Y ≤ Pr{let z ← X}[bad z] := by
  obtain ⟨prob,agree⟩ := censor_law bad eq
  have H := tv_split X Y Y Y bad _ agree (fun _ => rfl) le_rfl prob.symm.le
  let : MeasurableSpace A := ⊤
  simpa only [tv,measureETVDist_self,zero_add] using H

theorem tv_censor_map (X : ProbComp A) :
    tv (some <$> X) (censor bad <$> X) ≤ Pr{let z ← X}[bad z] := by
  let mark : Option A → Prop
    | none => True
    | some a => bad a
  have agree (p : Option A → Prop) :
      Pr{let z ← (some <$> X)}[p z ∧ ¬mark z] =
      Pr{let z ← (censor bad <$> X)}[p z ∧ ¬mark z] := by
    rw [prEvent_map,prEvent_map]
    apply prEvent_congr
    intro x
    by_cases h : bad x <;> simp [mark,h,censor]
  have right : Pr{let z ← (censor bad <$> X)}[mark z] = Pr{let z ← X}[bad z] := by
    rw [prEvent_map]
    apply prEvent_congr
    intro x
    by_cases h : bad x <;> simp [mark,h,censor]
  let : MeasurableSpace (Option A) := ⊤
  have H := tv_split (some <$> X) (censor bad <$> X) (censor bad <$> X)
    (censor bad <$> X) mark _ agree (fun _ => rfl)
    (by rw [prEvent_map]) right.le
  simpa only [tv,measureETVDist_self,zero_add] using H

theorem tv_defaultOn (X : ProbComp A) (a : A) (safe : ¬bad a) :
    tv X (defaultOn bad a <$> X) = Pr{let z ← X}[bad z] := by
  let : MeasurableSpace (Option A) := ⊤
  let : MeasurableSpace A := ⊤
  refine le_antisymm ?_ ?_
  · have H := (measureETVDist_map_le (some <$> X) (censor bad <$> X)
      (fun z => z.getD a) Measurable.of_discrete).trans (tv_censor_map bad X)
    rw [Functor.map_map,Functor.map_map] at H
    change measureETVDist (id <$> X) (defaultOn bad a <$> X) ≤ _ at H
    simpa only [tv,id_map] using H
  · have H := measure_absDiff_apply_le_measureETVDist X (defaultOn bad a <$> X)
      (s := {z | bad z}) MeasurableSet.of_discrete
    have zero : Pr{let z ← defaultOn bad a <$> X}[bad z] = 0 := by
      rw [prEvent_map]
      apply prEvent_eq_zero_of_forall_not
      intro x
      by_cases h : bad x <;> simp [h,safe,defaultOn,censor]
    rw [← prEvent_eq_evalDist_of_discrete _ bad,← prEvent_eq_evalDist_of_discrete _ bad,
      zero] at H
    simpa [tv] using H

end Socket.Credential.Session
