-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.VisibleSetup

/-! # Changing the distribution of a bounded conditional cost

For the common parameters and a choice of messages, a statistical
cost takes values in the unit interval. The change in its average
costs at most one copy of the change in the law of the choices.
No global countability requirement on the parameter space is needed. -/

namespace Socket.Credential.Session

open OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {A B : Type}

theorem underMap (p : ProbComp A) (f : A → B) (w : B → ℝ≥0∞) :
    average (f <$> p) w = average p (fun a => w (f a)) := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  simp only [average,evalDist_map p (f := f) Measurable.of_discrete,
    lintegral_map Measurable.of_discrete Measurable.of_discrete]

theorem underBind (p : ProbComp A) (q : A → ProbComp B) (w : B → ℝ≥0∞) :
    average (p >>= q) w = average p (fun a => average (q a) w) := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  exact lintegral_evalDist_bind p q Measurable.of_discrete Measurable.of_discrete

theorem underSwap (p : ProbComp A) (q : ProbComp B) (w : A → B → ℝ≥0∞) :
    average p (fun a => average q (w a)) =
      average q (fun b => average p (fun a => w a b)) := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  simp only [average,lintegral_evalDist_eq_tsum,← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _

private theorem pointCost (a b w : ℝ≥0∞) (hw : w ≤ 1) :
    (if b ≤ a then b else 0) + a*w ≤ (if b ≤ a then a else 0) + b*w := by
  split
  next h =>
    obtain ⟨d,rfl⟩ := exists_add_of_le h
    rw [add_mul,add_comm (b*w),← add_assoc]
    exact add_le_add_left (add_le_add_right (by simpa using
      (mul_le_mul_right hw d)) _) _
  next h => simpa using (mul_le_mul_left (le_of_not_ge h) w)

theorem averageVariation (p q : ProbComp A) (w : A → ℝ≥0∞) (unit : ∀ a, w a ≤ 1) :
    average p w ≤ average q w + tv p q := by
  classical
  let : MeasurableSpace A := ⊤
  let E := fun a => Pr{let x ← q}[x = a] ≤ Pr{let x ← p}[x = a]
  have h : Pr{let x ← q}[E x] + average p w ≤ Pr{let x ← p}[E x] + average q w := by
    simp only [average,lintegral_evalDist_eq_tsum,prEvent_eq_tsum_ite q E,
      prEvent_eq_tsum_ite p E,← tsum_add]
    exact tsum_le_tsum (fun x => pointCost _ _ _ (unit x))
  have H := measure_absDiff_apply_le_measureETVDist p q (s := {x | E x})
    MeasurableSet.of_discrete
  rw [← prEvent_eq_evalDist_of_discrete _ E,← prEvent_eq_evalDist_of_discrete _ E] at H
  refine ENNReal.le_of_add_le_add_left (prEvent_ne_top _) (h.trans ?_)
  rw [add_comm (average q w),← add_assoc]
  exact add_le_add (ENNReal.absDiff_le_iff.mp H).1 le_rfl

end Socket.Credential.Session
