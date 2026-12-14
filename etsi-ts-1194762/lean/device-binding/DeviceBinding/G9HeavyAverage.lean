-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9HeavyProbability

open OracleComp OracleSpec ENNReal
open scoped Classical
namespace DeviceBinding.Occupancy

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
noncomputable section

open SharedShaXmd SharedShaReplay SharedShaReplay.FourEntry SharedShaReplay.ShakeFork
open SharedShaReplay.FourEntry.PublicFour SharedShaReplay.FourEntry.PublicFour.FieldCells

/-- Lift a bound with two residual events from good environments to the
joint experiment. The auxiliary run and even its output type can depend
on the table. The exception is charged once, before observing success. -/
theorem average_good {D : Type} [Fintype D] [SampleableType D] {X : D → Type}
    (E : (d : D) → ProbComp (X d)) (ok : D → Prop)
    (loss : ℝ≥0∞) (fail first second : Sigma X → Prop)
    (pointwise : ∀ d, ok d →
      Pr{let z ← E d}[fail ⟨d,z⟩] ≤ loss +
        Pr{let z ← E d}[first ⟨d,z⟩] + Pr{let z ← E d}[second ⟨d,z⟩]) :
    Pr{let z ← after E}[fail z] ≤ loss + Pr{let z ← after E}[first z] +
      Pr{let z ← after E}[second z] + Pr{let d ← $ᵗ D}[¬ ok d] := by
  let : MeasurableSpace D := ⊤
  let runE := fun d => Sigma.mk d <$> E d
  let penalty := fun d => Pr{let x ← (pure d : ProbComp D)}[¬ ok x]
  have har (d : D) : Pr{let z ← runE d}[fail z] ≤ loss + Pr{let z ← runE d}[first z] +
      Pr{let z ← runE d}[second z] + penalty d := by
    by_cases h : ok d
    · simp only [runE, prEvent_map]
      exact (pointwise d h).trans le_self_add
    · have hp : penalty d = 1 := by simp [penalty, h]
      rw [hp]
      exact (prEvent_le_one _).trans (le_add_self)
  change Pr{let z ← ($ᵗ D) >>= runE}[fail z] ≤ _
  have bad : Pr{let d ← $ᵗ D}[¬ ok d] =
      ∫⁻ d, penalty d ∂𝒟[($ᵗ D : ProbComp D)] := by
    conv_lhs => rw [← bind_pure ($ᵗ D), prEvent_bind_eq_lintegral_of_discrete]
  unfold after
  rw [bad, prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete,
      prEvent_bind_eq_lintegral_of_discrete]
  refine (MeasureTheory.lintegral_mono har).trans ?_
  rw [MeasureTheory.lintegral_add_right _ (measurable_of_countable _),
    MeasureTheory.lintegral_add_right _ (measurable_of_countable _),
    MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_of_le_one_right' (evalDist_apply_univ_le_one ($ᵗ D))) le_rfl) le_rfl) le_rfl

end
end DeviceBinding.Occupancy
