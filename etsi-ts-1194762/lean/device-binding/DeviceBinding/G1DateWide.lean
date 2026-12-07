-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1DatePrivacy
import DeviceBinding.G1ScalarTape

/-! # The registered DATE proof with independently sampled 48-octet words -/

namespace DeviceBinding.AcceptedTranscript.G2

open CanonicalFourSlot Socket OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000


private abbrev DateProof := Agm.Range.Proof BLSScalar BlsG1
private abbrev DateIndex (n : Nat) := Fin n ⊕ (Fin (n + 1) × Fin 3)

/-- The first coordinates open the nonfinal digits, followed by three masks per digit. -/
private def dateCoordinatesEquiv (n : Nat) : (DateIndex n → BLSScalar) ≃ DateRange.Tape BLSScalar n where
  toFun f := (fun i => f (.inl i), fun i => (f (.inr (i, 0)), f (.inr (i, 1)), f (.inr (i, 2))))
  invFun t
    | .inl i => t.1 i
    | .inr (i, 0) => (t.2 i).1
    | .inr (i, 1) => (t.2 i).2.1
    | .inr (i, 2) => (t.2 i).2.2
  left_inv f := by
    funext j
    rcases j with i | ⟨i, j⟩
    · rfl
    · fin_cases j <;> rfl
  right_inv _ := rfl

variable {N : Nat} (cfg : DateRangePortConfig N)

private abbrev lastDigit := BbsDate.Profile.intervalLast (dateWidth cfg)

/-- The independent DATE draw includes one opening per nonfinal digit and each response mask. -/
noncomputable def registeredDateWideTape : ProbComp (DateScalarTape cfg) :=
  dateCoordinatesEquiv (lastDigit cfg) <$> wideScalarCoordinates (DateIndex (lastDigit cfg))

/-- The number of independent 48-octet DATE draws at the registered range. -/
def dateWideScalarBudget : Nat := lastDigit cfg + (lastDigit cfg + 1) * 3

variable (pg : PedGens BlsG1) (s : DateRangePortStatement)
variable (cyclic : Function.Bijective (fun r : BLSScalar => r • pg.Y1))
variable {Device : Type} [SampleableType Device]

/-- Run the real DATE proof using the independent 48-octet tape. The challenge
    retains the padded word and original cache from the same registered lookup. -/
noncomputable def dateWide (opening : BLSScalar × BLSScalar) : ScalarRun Device DateProof :=
  dateFromSampler cfg pg s cyclic opening (registeredDateWideTape cfg)

private theorem registeredDateWideTape_tv :
    letI : MeasurableSpace (DateScalarTape cfg) := ⊤
    measureETVDist (registeredDateWideTape cfg) ($ᵗ DateScalarTape cfg) ≤
      (dateWideScalarBudget cfg : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (DateScalarTape cfg) := ⊤
  let pack := dateCoordinatesEquiv (lastDigit cfg)
  have law : (pack <$> ($ᵗ (DateIndex (lastDigit cfg) → BLSScalar))) =ᵈ ($ᵗ DateScalarTape cfg) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective pack.bijective
  rw [← Socket.measureETVDist_congr EvalDistEq.rfl law]
  change measureETVDist (pack <$> wideScalarCoordinates (DateIndex (lastDigit cfg)))
    (pack <$> ($ᵗ (DateIndex (lastDigit cfg) → BLSScalar))) ≤ _
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  have budget : Fintype.card (DateIndex (lastDigit cfg)) = dateWideScalarBudget cfg := by
    simp [DateIndex, dateWideScalarBudget]
  simpa only [budget] using wideScalarCoordinates_tv (pure ∘ pack)

/-- Swapping the real DATE mask law costs one scalar sampler term per draw. -/
theorem dateWide_uniform_tv (opening : BLSScalar × BLSScalar)
    (cache : Cache Key (FieldWord × Device)) :
    letI : MeasurableSpace (Option DateProof × Cache Key (FieldWord × Device)) := ⊤
    measureETVDist ((fun o => (some o.1, o.2)) <$> (dateWide cfg pg s cyclic opening).run cache)
      ((fun o => (some o.1, o.2)) <$> (dateFromSampler cfg pg s cyclic opening ($ᵗ DateScalarTape cfg)).run cache) ≤
      (dateWideScalarBudget cfg : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Option DateProof × Cache Key (FieldWord × Device)) := ⊤
  let : MeasurableSpace (DateScalarTape cfg) := ⊤
  let : MeasurableSpace (DateProof × Cache Key (FieldWord × Device)) := ⊤
  unfold dateWide
  rw [dateFromSampler_run, dateFromSampler_run]
  exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans
    ((measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans (registeredDateWideTape_tv cfg))

/-- DATE simulation charges exactly its 48-octet tape replacement and hits
    at the DATE DST in the actual reached mixed cache. -/
theorem dateWide_sim_tv (opening : BLSScalar × BLSScalar)
    (hw : DateRange.Related (dateModel cfg pg s cyclic) (dateWitness cfg opening))
    (cache : Cache Key (FieldWord × Device)) (prior : Finset ByteArray) (cover : CoversScalarSlot 1 prior cache) :
    letI : MeasurableSpace (Option DateProof × Cache Key (FieldWord × Device)) := ⊤
    measureETVDist ((fun o => (some o.1, o.2)) <$> (dateWide cfg pg s cyclic opening).run cache)
      ((dateSim cfg pg s cyclic).run cache) ≤
      (dateWideScalarBudget cfg : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ +
        (prior.card : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Option DateProof × Cache Key (FieldWord × Device)) := ⊤
  exact (measureETVDist_triangle _ _ _).trans
    (add_le_add (dateWide_uniform_tv cfg pg s cyclic opening cache)
      (dateUniform_sim_tv cfg pg s cyclic opening hw cache prior cover))

end DeviceBinding.AcceptedTranscript.G2
