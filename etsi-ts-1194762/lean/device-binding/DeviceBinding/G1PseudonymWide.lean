-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1PseudonymPrivacy
import DeviceBinding.G1ScalarTape

/-! # The registered 48-octet polynomial pseudonym sampler and its simulator -/

namespace DeviceBinding.AcceptedTranscript.G2

open CanonicalFourSlot Socket OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

private abbrev Masks (k : Nat) := Pseudonym.Openings BLSScalar k
private abbrev PmProof (k : Nat) := Pseudonym.Proof BLSScalar k

private def pmCoordinatesEquiv (A : Type) (k : Nat) : (Fin k × Fin 2 → A) ≃ (Fin k → A × A) where
  toFun f i := (f (i, 0), f (i, 1))
  invFun v
    | (i, 0) => (v i).1
    | (i, 1) => (v i).2
  left_inv f := by
    funext j
    obtain ⟨i, j⟩ := j
    fin_cases j <;> rfl
  right_inv _ := rfl

private theorem registeredPseudonymWideMask_coordinates (k : Nat) :
    registeredPseudonymWideMask k =ᵈ pmCoordinatesEquiv BLSScalar k <$> wideScalarCoordinates (Fin k × Fin 2) := by
  cases k with
  | zero =>
    let make (v : Fin 0 × Fin 2 → FieldWord) := pmCoordinatesEquiv BLSScalar 0 (scalarAnswer ∘ v)
    have constant : make = (fun _ => (Fin.elim0 : Fin 0 → BLSScalar × BLSScalar)) := by
      funext v i
      exact Fin.elim0 i
    unfold registeredPseudonymWideMask wideScalarCoordinates
    rw [← comp_map]
    change pure Fin.elim0 =ᵈ make <$> ($ᵗ (Fin 0 × Fin 2 → FieldWord))
    rw [constant, map_eq_bind_pure_comp]
    exact (EvalDistEq.bind_const _ _).symm
  | succ k =>
    let pairWords := pmCoordinatesEquiv FieldWord (k + 1)
    let reduce (word : Fin (k + 1) → FieldWord × FieldWord) (i : Fin (k + 1)) :=
      (scalarAnswer (word i).1, scalarAnswer (word i).2)
    have uniform := (SampleableType.map_uniformSample_evalDistEq_of_bijective pairWords.bijective).map reduce
    rw [← comp_map] at uniform
    unfold wideScalarCoordinates
    rw [← comp_map]
    exact (pseudonymWideMask_words k).trans uniform.symm

variable {N k : Nat} (cfg : PolynomialPseudonymPortConfig N k) (pg : PedGens BlsG1)
variable (s : PolynomialPseudonymPortStatement k) (w : Masks k)
variable {Device : Type} [SampleableType Device]

/-- The actual registered PM program uses two independent reduced words per
    coefficient. Compare its entire run, including any cache and abort. -/
theorem pseudonymWide_uniform_tv (cache : Cache Key (FieldWord × Device)) :
    letI : MeasurableSpace (Option (PmProof k) × Cache Key (FieldWord × Device)) := ⊤
    measureETVDist ((pseudonymFromSampler cfg pg s w (registeredPseudonymWideMask k)).run cache)
      ((pseudonymFromSampler cfg pg s w ($ᵗ Masks k)).run cache) ≤
      ((2 * k : Nat) : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Option (PmProof k) × Cache Key (FieldWord × Device)) := ⊤
  let pack := pmCoordinatesEquiv BLSScalar k
  let run (mask : Masks k) := (pseudonymFromMask cfg pg s w mask).run cache
  let shaped (v : Fin k × Fin 2 → BLSScalar) := run (pack v)
  have uniform := (SampleableType.map_uniformSample_evalDistEq_of_bijective pack.bijective).bind_left run
  have wide := (registeredPseudonymWideMask_coordinates k).bind_left run
  rw [bind_map_left] at uniform wide
  simp only [pseudonymFromSampler, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  change measureETVDist (registeredPseudonymWideMask k >>= run) (($ᵗ Masks k) >>= run) ≤ _
  rw [Socket.measureETVDist_congr wide uniform.symm]
  have budget : Fintype.card (Fin k × Fin 2) = 2 * k := by
    simp [Nat.mul_comm]
  simpa only [budget] using wideScalarCoordinates_tv shaped

/-- The registered PM proof simulator charges mask reduction and prior PM DST
    hits. Neither branch performs an oracle lookup on an identity T₂. -/
theorem pseudonymWide_sim_tv (hw : Pseudonym.ValidWitness pg (cfg.native s) w)
    (cache : Cache Key (FieldWord × Device)) (prior : Finset ByteArray) (cover : CoversScalarSlot 2 prior cache) :
    letI : MeasurableSpace (Option (PmProof k) × Cache Key (FieldWord × Device)) := ⊤
    measureETVDist ((pseudonymFromSampler cfg pg s w (registeredPseudonymWideMask k)).run cache)
      ((pseudonymSim cfg pg s).run cache) ≤ ((2 * k : Nat) : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ +
        (prior.card : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Option (PmProof k) × Cache Key (FieldWord × Device)) := ⊤
  exact (measureETVDist_triangle _ _ _).trans
    (add_le_add (pseudonymWide_uniform_tv cfg pg s w cache)
      (pseudonymUniform_sim_tv cfg pg s w hw cache prior cover))

end DeviceBinding.AcceptedTranscript.G2
