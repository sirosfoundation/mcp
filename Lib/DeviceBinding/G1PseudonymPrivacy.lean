-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2FourHolder
import DeviceBinding.G1ScalarContinuation

/-! # The polynomial pseudonym continuation on the mixed cache -/

namespace DeviceBinding.AcceptedTranscript.G2

open CanonicalFourSlot Socket OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

variable {N k : Nat} (cfg : PolynomialPseudonymPortConfig N k) (pg : PedGens BlsG1)
variable (s : PolynomialPseudonymPortStatement k)

private abbrev Masks (k : Nat) := Pseudonym.Openings BLSScalar k
private abbrev PmProof (k : Nat) := Pseudonym.Proof BLSScalar k

private def pmText (mask : Masks k) : ByteArray :=
  cfg.payload s (Pseudonym.representation pg (cfg.native s) mask)

private noncomputable def pmKeep (mask : Masks k) : Bool :=
  decide ((Pseudonym.representation pg (cfg.native s) mask).2 ≠ 0)

private theorem pmText_point (w : Masks k) (hw : Pseudonym.ValidWitness pg (cfg.native s) w)
    (text : ByteArray) :
    Pr{let mask ← $ᵗ Masks k}[pmText cfg pg s mask = text] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  classical
  let repr := Pseudonym.representation pg (cfg.native s)
  let L := (LinearMap.snd BLSScalar (Fin k → BlsG1) BlsG1).comp repr
  have direction : L w ≠ 0 := by
    change (repr w).2 ≠ 0
    rw [hw.2.2]
    exact hw.1.2.2.2.2.1
  by_cases existsText : ∃ t, cfg.payload s t = text
  · obtain ⟨t, rfl⟩ := existsText
    refine (prEvent_mono _ _ (fun mask => L mask = t.2) (fun mask h => ?_)).trans ?_
    · exact congrArg Prod.snd (cfg.payload_inj h).2
    · simpa only [ZMod.card] using Pseudonym.uniform_linear_fiber_le L w direction t.2
  · exact (prEvent_eq_zero_of_forall_not _ _ (fun a h => existsText ⟨repr a, h⟩)).trans_le zero_le

variable {Device : Type} [SampleableType Device]

private theorem pmFromMask_lookup (w mask : Masks k) (cache : Cache Key (FieldWord × Device)) :
    (pseudonymFromMask cfg pg s w mask).run cache =
      ScalarContinuation.lookup (scalarKey 2 (pmText cfg pg s mask)) (pmKeep cfg pg s mask)
        (fun word => (scalarAnswer word, Pseudonym.responseShift (scalarAnswer word) w mask)) cache := by
  by_cases h : (Pseudonym.representation pg (cfg.native s) mask).2 = 0
  · simp [pseudonymFromMask, h, StateT.run_pure, ScalarContinuation.lookup, pmKeep]
  · simp [pseudonymFromMask, h, pmText, ScalarContinuation.lookup, pmKeep]

/-- Use only the original public PM statement and a new response vector. The
    reconstructed identity T₂ test aborts before programming any oracle key. -/
noncomputable def pseudonymSim : ScalarRun Device (Option (PmProof k)) := fun cache => do
  let answer ← $ᵗ (FieldWord × Device)
  let response ← $ᵗ Masks k
  let proof := (scalarAnswer answer.1, response)
  let first := (cfg.fs pg).firstMsg s proof
  pure (ScalarContinuation.program (scalarKey 2 (cfg.payload s first)) (decide (first.2 ≠ 0))
    proof answer cache)

/-- The simulator writes only to the actual registered key of its own slot. -/
theorem pseudonymSim_offSlot (cache : Cache Key (FieldWord × Device)) (key : Key)
    (off : ∀ text, key ≠ scalarKey 2 text) {z : Option (PmProof k) × Cache Key (FieldWord × Device)}
    (hz : z ∈ support ((pseudonymSim cfg pg s).run cache)) : z.2 key = cache key := by
  simp only [pseudonymSim, StateT.run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨answer, _, tape, _, rfl⟩ := hz
  exact ScalarContinuation.program_other (off _) _ _ _ _

private theorem pmProgram_eq_sim (w : Masks k) (hw : Pseudonym.ValidWitness pg (cfg.native s) w)
    (cache : Cache Key (FieldWord × Device)) :
    (do
      let mask ← $ᵗ Masks k
      let answer ← $ᵗ (FieldWord × Device)
      let c := scalarAnswer answer.1
      pure (ScalarContinuation.program (scalarKey 2 (pmText cfg pg s mask)) (pmKeep cfg pg s mask)
        (c, Pseudonym.responseShift c w mask) answer cache)) =ᵈ (pseudonymSim cfg pg s).run cache := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right ($ᵗ (FieldWord × Device)) fun answer => ?_
  let c := scalarAnswer answer.1
  let render (response : Masks k) : ProbComp _ :=
    let proof := (c, response)
    let first := (cfg.fs pg).firstMsg s proof
    pure (ScalarContinuation.program (scalarKey 2 (cfg.payload s first)) (decide (first.2 ≠ 0))
      proof answer cache)
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (Pseudonym.responseShift c w).bijective).bind_left render
  rw [bind_map_left] at law
  refine (EvalDistEq.bind_right ($ᵗ Masks k) (fun mask => ?_)).trans law
  have first : (cfg.fs pg).firstMsg s (c, Pseudonym.responseShift c w mask) =
      Pseudonym.representation pg (cfg.native s) mask :=
    Pseudonym.recompute_honest pg (cfg.native s) w mask hw c
  simp only [first, pmText, pmKeep]
  exact EvalDistEq.rfl

/-- The uniform-mask hybrid simulates the exact registered PM program. Its
    identity abort leaves the cache unchanged in both worlds. -/
theorem pseudonymUniform_sim_tv (w : Masks k) (hw : Pseudonym.ValidWitness pg (cfg.native s) w)
    (cache : Cache Key (FieldWord × Device)) (prior : Finset ByteArray) (cover : CoversScalarSlot 2 prior cache) :
    letI : MeasurableSpace (Option (PmProof k) × Cache Key (FieldWord × Device)) := ⊤
    measureETVDist ((pseudonymFromSampler cfg pg s w ($ᵗ Masks k)).run cache)
      ((pseudonymSim cfg pg s).run cache) ≤ (prior.card : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Option (PmProof k) × Cache Key (FieldWord × Device)) := ⊤
  have law := pmProgram_eq_sim cfg pg s w hw cache
  rw [← Socket.measureETVDist_congr EvalDistEq.rfl law]
  have real : (pseudonymFromSampler cfg pg s w ($ᵗ Masks k)).run cache =
      (($ᵗ Masks k) >>= fun mask =>
        ScalarContinuation.lookup (scalarKey 2 (pmText cfg pg s mask)) (pmKeep cfg pg s mask)
          (fun word => (scalarAnswer word, Pseudonym.responseShift (scalarAnswer word) w mask)) cache) := by
    simp only [pseudonymFromSampler, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    exact bind_congr fun mask => pmFromMask_lookup cfg pg s w mask cache
  rw [real]
  exact ScalarContinuation.lookup_program_tv _ 2 _ _ _ cache prior cover (pmText_point cfg pg s w hw)

end DeviceBinding.AcceptedTranscript.G2
