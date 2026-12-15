-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AdaptiveSession

/-! # Visible distance under one-sided suppression
A visible status separates every changed output. Common failures cost nothing,
including those with different retained public prefix data on different runs. -/

namespace Socket.Credential.Session
open OracleComp OracleSpec ENNReal MeasureTheory

variable {X Y : Type} (src : ProbComp X) (left right : X → Y) (seen : Y → Prop)

theorem oneSided_tv
    (drop : ∀ x, left x ≠ right x → seen (left x) ∧ ¬ seen (right x)) :
    tv (left <$> src) (right <$> src) = Pr{let x ← src}[left x ≠ right x] := by
  classical
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace Y := ⊤
  unfold tv
  refine le_antisymm ?_ ?_
  · rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
    refine (measureETVDist_bind_bind_le_of_bad src _ _
      Measurable.of_discrete Measurable.of_discrete
      (bad := {x | left x ≠ right x}) MeasurableSet.of_discrete 0
      (ae_of_all _ fun x hx => ?_)).trans ?_
    · have h : left x = right x := not_not.mp hx
      simp only [Function.comp_apply,h,measureETVDist_self,le_refl]
    rw [zero_mul,add_zero,← prEvent_eq_evalDist_of_discrete src (fun x => left x ≠ right x)]
  · have H := measure_absDiff_apply_le_measureETVDist (left <$> src) (right <$> src)
      (s := {v | seen v}) MeasurableSet.of_discrete
    rw [← prEvent_eq_evalDist_of_discrete _ seen,
      ← prEvent_eq_evalDist_of_discrete _ seen,prEvent_map,prEvent_map] at H
    have split : Pr{let x ← src}[seen (left x)] =
        Pr{let x ← src}[seen (right x)] + Pr{let x ← src}[left x ≠ right x] := by
      rw [prEvent_eq_tsum_ite,prEvent_eq_tsum_ite,prEvent_eq_tsum_ite,← tsum_add]
      refine tsum_congr fun x => ?_
      by_cases h : left x = right x
      · simp [h]
      · obtain ⟨hl,hr⟩ := drop x h
        simp [h,hl,hr]
    rw [split] at H
    have h := (ENNReal.absDiff_le_iff.mp H).1
    exact ENNReal.le_of_add_le_add_left (ne_of_lt ((prEvent_le_one _).trans_lt
      ENNReal.one_lt_top)) h

end Socket.Credential.Session
