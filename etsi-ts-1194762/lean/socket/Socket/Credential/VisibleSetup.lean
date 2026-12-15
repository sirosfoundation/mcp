-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AdaptiveSession
import ToMathlib.MeasureTheory.Measure.TotalVariation.Variation

/-! # A visible setup sampled once

With one common setup distribution, the distance of joint views equals
the average of the conditional distances. Each side reveals the setup,
so a distinguishing event can choose its test separately at every value.
The event in the lower bound is for the analysis only. -/

namespace Socket.Credential.Session.Visible

open OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {A B : Type}

def showWith (p : ProbComp A) (f : A → ProbComp B) : ProbComp (A × B) := do
  let a ← p
  Prod.mk a <$> f a

theorem maximizing (p q : ProbComp A) :
    ∃ event : A → Prop,
      Pr{let x ← q}[event x] + tv p q = Pr{let x ← p}[event x] := by
  let : MeasurableSpace A := ⊤
  obtain ⟨s,h⟩ := exists_isHahnDecomposition 𝒟[q] 𝒟[p]
  have le : 𝒟[q] s ≤ 𝒟[p] s := by simpa only [Measure.restrict_apply_self] using h.le_on s
  refine ⟨fun x => x ∈ s,?_⟩
  rw [prEvent_eq_evalDist_of_discrete,prEvent_eq_evalDist_of_discrete]
  change 𝒟[q] s + measureETVDist p q = 𝒟[p] s
  rw [measureETVDist_comm,measureETVDist,Measure.statEDist_eq_max_of_isHahnDecomposition h,
    prob_compl_eq_one_sub h.measurableSet,prob_compl_eq_one_sub h.measurableSet,
    ENNReal.sub_sub_sub_cancel_left ENNReal.one_ne_top (evalDist_apply_le_one p s),
    max_self,add_tsub_cancel_of_le le]

theorem showWith_distance (p : ProbComp A) (f g : A → ProbComp B) :
    tv (showWith p f) (showWith p g) = average p (fun a => tv (f a) (g a)) := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  let : MeasurableSpace (A × B) := ⊤
  apply le_antisymm
  · have U := weighted p p (fun a => Prod.mk a <$> f a) (fun a => Prod.mk a <$> g a)
      (fun a => tv (f a) (g a)) (fun a _ =>
        measureETVDist_map_le _ _ _ Measurable.of_discrete)
    rw [same,zero_add] at U
    exact U
  choose e ok using fun a => maximizing (f a) (g a)
  let test := fun z : A × B => e z.1 z.2
  have E : Pr{let z ← showWith p g}[test z] + average p (fun a => tv (f a) (g a)) =
      Pr{let z ← showWith p f}[test z] := by
    rw [average,showWith,showWith,prEvent_bind_eq_lintegral_of_discrete,
      prEvent_bind_eq_lintegral_of_discrete,← lintegral_add_left Measurable.of_discrete]
    refine lintegral_congr (fun a => ?_)
    rw [prEvent_map,prEvent_map]
    exact ok a
  have H := measure_absDiff_apply_le_measureETVDist (showWith p f) (showWith p g)
    (s := {z | test z}) MeasurableSet.of_discrete
  rw [← prEvent_eq_evalDist_of_discrete _ test,← prEvent_eq_evalDist_of_discrete _ test] at H
  exact ENNReal.le_of_add_le_add_left (prEvent_ne_top _) (E.le.trans (ENNReal.absDiff_le_iff.mp H).1)

theorem setup_le (p q : ProbComp A) (f g : A → ProbComp B) :
    tv p q ≤ tv (showWith p f) (showWith q g) := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace (A × B) := ⊤
  have proj (d : ProbComp A) (k : A → ProbComp B) : Prod.fst <$> showWith d k =ᵈ d := by
    simp only [showWith,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
    refine EvalDistEq.trans (my := d >>= fun a => pure a) (EvalDistEq.bind_right d (fun a => ?_)) ?_
    · exact EvalDistEq.bind_const _ _
    · simp
  refine le_trans ?_ (measureETVDist_map_le (showWith p f) (showWith q g) Prod.fst
    Measurable.of_discrete)
  unfold tv measureETVDist
  rw [(proj p f).evalDist_eq,(proj q g).evalDist_eq]

theorem average_distance_le (p q : ProbComp A) (f g : A → ProbComp B) :
    average p (fun a => tv (f a) (g a)) ≤ tv (showWith p f) (showWith q g) + tv p q := by
  let : MeasurableSpace (A × B) := ⊤
  rw [← showWith_distance]
  refine (measureETVDist_triangle _ (showWith q g) _).trans (add_le_add le_rfl ?_)
  let : MeasurableSpace A := ⊤
  rw [showWith,showWith]
  exact (postprocess _ _ _).trans_eq (measureETVDist_comm q p)

end Socket.Credential.Session.Visible
