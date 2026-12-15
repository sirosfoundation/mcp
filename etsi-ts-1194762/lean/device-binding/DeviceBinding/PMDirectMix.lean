-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PMDirectSplit
import Socket.Credential.Censor
import Socket.Proofs.Priv.Stat

/-! # Visible exceptional outcome of a field draw

The change in output law is exactly one field inverse when the direct
continuation always passes a public test that the fallback fails. -/

namespace DeviceBinding.PMDirect

open OracleComp ENNReal MeasureTheory Socket Socket.Credential

variable {F A : Type} [Field F] [DecidableEq F] [SampleableType F] [Fintype F]

def mix (F : Type) [Field F] [DecidableEq F] [SampleableType F]
    (stop : A) (next : ProbComp A) : ProbComp A := do
  let a ← $ᵗ F
  if a = 0 then pure stop else next

theorem single_zero :
    Pr{let x ← $ᵗ F}[x = 0] = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample]
  simp [Finset.filter_eq']

theorem exceptional (stop : A) (next : ProbComp A) (test : A → Prop)
    (fails : ¬test stop) (passes : Pr{let x ← next}[test x] = 1) :
    Pr{let x ← mix F stop next}[¬test x] = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have E : (fun x => ¬test x) <$> mix F stop next =ᵈ (fun a => a = 0) <$> ($ᵗ F) := by
    rw [mix,map_bind,map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun a => ?_
    by_cases q : a = 0
    · simp only [q,ite_true,map_pure,fails,not_false_eq_true,Function.comp_apply]
      exact EvalDistEq.rfl
    · rw [ite_eq_right q]
      have K : (fun x => ¬test x) <$> next = (fun _ => a = 0) <$> next := by
        rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
        apply bind_congr_of_forall_mem_support
        intro x hx
        have good := (prEvent_eq_one_iff _ _).mp passes x hx
        simp [good,q]
      rw [K]
      exact OracleComp.EvalDistEq.map_const _ _
  have law := E.prEvent_eq id
  simp only [prEvent_map,id] at law
  exact law.trans single_zero

theorem mix_tv (stop : A) (next : ProbComp A) (test : A → Prop)
    (fails : ¬test stop) (passes : Pr{let x ← next}[test x] = 1) :
    Session.tv (mix F stop next) next = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace F := ⊤
  unfold Session.tv
  refine le_antisymm ?_ ?_
  · have K := (OracleComp.EvalDistEq.bind_const ($ᵗ F) next).symm
    rw [measureETVDist_congr EvalDistEq.rfl K]
    refine (measureETVDist_bind_bind_le_of_bad ($ᵗ F)
      (fun a => if a = 0 then pure stop else next) (fun _ => next)
      Measurable.of_discrete Measurable.of_discrete (bad := {a | a = 0})
      MeasurableSet.of_discrete 0 (ae_of_all _ fun a ha => ?_)).trans ?_
    · rw [ite_eq_right (show a ≠ 0 from ha),measureETVDist_self]
    rw [zero_mul,add_zero,← prEvent_eq_evalDist_of_discrete ($ᵗ F) (fun a => a = 0)]
    exact single_zero.le
  · have Z : Pr{let x ← next}[¬test x] = 0 :=
      (prEvent_eq_zero_iff _ _).mpr (fun x hx =>
        not_not.mpr ((prEvent_eq_one_iff _ _).mp passes x hx))
    have low := measure_absDiff_apply_le_measureETVDist (mix F stop next)
      next (s := {x | ¬test x}) MeasurableSet.of_discrete
    rw [← prEvent_eq_evalDist_of_discrete _ (fun x => ¬test x),
      ← prEvent_eq_evalDist_of_discrete _ (fun x => ¬test x),
      exceptional stop next test fails passes,Z] at low
    simpa using low

end DeviceBinding.PMDirect
