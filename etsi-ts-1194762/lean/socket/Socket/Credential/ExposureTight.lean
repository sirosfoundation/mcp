-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.ExpectedVisits
import Socket.Credential.SetupSelection

/-! # The excess term is sharp for a one-request selection test

For any distribution of public labels the upper bound is attained
for every choice of weights in [0,1]. In particular the unconditional
occupancy weights miss almost all the cost on a large uniform label
space if the excess term is dropped. -/

namespace Socket.Credential.Session.Visible.Selection

open OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {I : Type} [DecidableEq I]

theorem occupancy (a i : I) :
    visits (answer (reply true) a) (single a) () i = hit i a := by
  let : MeasurableSpace (I × Unit × Unit) := ⊤
  let : MeasurableSpace (Bool × Unit) := ⊤
  simp [visits,expected,single,average]

theorem tail (a : I) (w : I → ℝ≥0∞) :
    ∑' i, (visits (answer (reply true) a) (single a) () i - w i) = 1 - w a := by
  rw [tsum_eq_single a]
  · simp [occupancy,hit]
  · intro j ne
    simp [occupancy,hit,Ne.symm ne]

variable (p : ProbComp I) (w : I → ℝ≥0∞)

theorem estimated :
    (∑' i, w i * tv (showWith p (fun a => reply false a i))
        (showWith p (fun a => reply true a i))) = average p w := by
  let : MeasurableSpace I := ⊤
  simp only [fixed_mass,average,lintegral_evalDist_eq_tsum,mul_comm]

theorem exact_extra :
    excess (reply true) p single (fun _ => ()) w =
      average p (fun a => 1 - w a) := by
  simp only [excess,tail]

theorem sharp (cap : ∀ a ∈ support p, w a ≤ 1) :
    tv (interact p (reply false) single (fun _ => ()))
      (interact p (reply true) single (fun _ => ())) =
      (∑' i, w i * tv (showWith p (fun a => reply false a i))
        (showWith p (fun a => reply true a i))) +
        excess (reply true) p single (fun _ => ()) w := by
  let : MeasurableSpace I := ⊤
  rw [adaptive_distance,estimated,exact_extra,average,average,← lintegral_add_left
    Measurable.of_discrete]
  have E : ∀ᵐ a ∂𝒟[p], w a + (1 - w a) = 1 :=
    ae_evalDist_of_forall_mem_support p fun a ha => add_tsub_cancel_of_le (cap a ha)
  exact (lintegral_congr_ae E).trans (by simp) |>.symm

section Uniform
variable [Fintype I] [SampleableType I]

theorem unconditional_count (i : I) :
    average ($ᵗ I) (fun a => visits (answer (reply true) a) (single a) () i) =
      (Fintype.card I : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace I := ⊤
  rw [← fixed_uniform i,fixed_mass]
  have E := prEvent_bind_eq_lintegral_of_discrete ($ᵗ I) pure (fun x => x = i)
  rw [bind_pure] at E
  refine (lintegral_congr ?_).trans E.symm
  intro a
  by_cases e : a = i <;> simp [occupancy,hit,e]

theorem uniform_cost :
    let low : ℝ≥0∞ := (Fintype.card I : ℝ≥0∞)⁻¹
    let x := fun i : I => average ($ᵗ I) (fun a =>
      visits (answer (reply true) a) (single a) () i)
    (∑' i, x i * tv (showWith ($ᵗ I) (fun a => reply false a i))
        (showWith ($ᵗ I) (fun a => reply true a i))) = low ∧
    excess (reply true) ($ᵗ I) single (fun _ => ()) x = 1 - low := by
  let : MeasurableSpace I := ⊤
  simp only [estimated,exact_extra,unconditional_count]
  simp [average]

end Uniform

end Socket.Credential.Session.Visible.Selection
