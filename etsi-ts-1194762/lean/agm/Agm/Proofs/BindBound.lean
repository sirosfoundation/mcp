-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.RelDL

/-!
# P5.15 Integrating pointwise bounds over a draw

`prEvent_bind_lintegral'`: the probability after a draw is the integral of the continuation's;
`prEvent_bind_le_add_const`, `prEvent_bind_le_add3`: pointwise bounds with an additive constant
survive a common draw (the distribution has total mass at most one).
-/

namespace Agm

open OracleComp
open scoped ENNReal

theorem prEvent_bind_lintegral' {α : Type} (mx : ProbComp α) (F' : α → ProbComp Prop) :
    let _ : MeasurableSpace α := ⊤
    prEvent (mx >>= F') = ∫⁻ x, prEvent (F' x) ∂evalDist mx := by
  intro _
  simpa using prEvent_bind_eq_lintegral_of_discrete mx F' id

theorem prEvent_bind_le_add_const {α : Type} (mx : ProbComp α) (F' G' : α → ProbComp Prop)
    (ε : ℝ≥0∞) (h : ∀ a, prEvent (F' a) ≤ prEvent (G' a) + ε) :
    prEvent (mx >>= F') ≤ prEvent (mx >>= G') + ε := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_lintegral', prEvent_bind_lintegral']
  calc _ ≤ ∫⁻ x, (prEvent (G' x) + ε) ∂evalDist mx := MeasureTheory.lintegral_mono h
    _ = ∫⁻ x, prEvent (G' x) ∂evalDist mx + ε * evalDist mx Set.univ := by
        rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const]
    _ ≤ _ := add_le_add_right (mul_le_of_le_one_right' (evalDist_apply_univ_le_one mx)) _

/-- A pointwise bound by three events and a constant survives a common draw. -/
theorem prEvent_bind_le_add3 {α : Type} (mx : ProbComp α) (F' G1 G2 G3 : α → ProbComp Prop)
    (ε : ℝ≥0∞) (h : ∀ a, prEvent (F' a) ≤ prEvent (G1 a) + prEvent (G2 a) + prEvent (G3 a) + ε) :
    prEvent (mx >>= F') ≤
      prEvent (mx >>= G1) + prEvent (mx >>= G2) + prEvent (mx >>= G3) + ε := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_lintegral', prEvent_bind_lintegral', prEvent_bind_lintegral',
    prEvent_bind_lintegral']
  calc _ ≤ ∫⁻ x, (prEvent (G1 x) + prEvent (G2 x) + prEvent (G3 x) + ε) ∂evalDist mx :=
        MeasureTheory.lintegral_mono h
    _ = ∫⁻ x, prEvent (G1 x) ∂evalDist mx + ∫⁻ x, prEvent (G2 x) ∂evalDist mx +
          ∫⁻ x, prEvent (G3 x) ∂evalDist mx + ε * evalDist mx Set.univ := by
        rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const,
          MeasureTheory.lintegral_add_left Measurable.of_discrete,
          MeasureTheory.lintegral_add_left Measurable.of_discrete]
    _ ≤ _ := add_le_add_right (mul_le_of_le_one_right' (evalDist_apply_univ_le_one mx)) _

end Agm
