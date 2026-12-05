-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedPublicShakeExecution
import DeviceBinding.RandomEnrollmentAverage

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd CanonicalFourSlot Socket ENNReal

variable {G1 Out State Nonce : Type} {limbs L : Nat} {cfg : TransferConfig}
variable [SampleableType Nonce]

/-- Condition on the actual first SHA reply and retain that reply in the
    cache used by the rest of the original mixed public verifier. -/
theorem queriedSchema_public_quadratic
    (address : ByteArray) (mixed : BindingDigest → OracleComp MixedPublicReads Bool)
    (trials : BindingDigest → Finset ByteArray → Finset ByteArray → EnrollmentTrials)
    (Q N cost : ℝ) (err : ℝ≥0∞) (Qone : 1 ≤ Q) (Nnonneg : 0 ≤ N) (costNonneg : 0 ≤ cost) :
    let seeded := fun d => runMixedPublic (mixed d) (Function.update (fun _ => none) address (some d))
    (∀ d, ∃ shakeFoot : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, shakeFoot ⊆ shakeKeys →
      ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      let p := (adv (seeded d)).toReal
      let g := trials d shakeKeys keys
      p ^ 2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + p / N)) →
    ∃ shakeFoot : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, shakeFoot ⊆ shakeKeys →
      ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      let p := (adv (runMixedPublic
        (MixedPublicReads.query (.inl (.inr address)) >>= mixed) (fun _ => none))).toReal
      let g := EnrollmentTrials.average ($ᵗ BindingDigest) (fun d => trials d shakeKeys keys)
      p ^ 2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + p / N) := by
  intro seeded point
  let boundAt (d : BindingDigest) (shakeKeys keys : Finset ByteArray) :=
    let p := (adv (seeded d)).toReal
    let g := trials d shakeKeys keys
    p ^ 2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + p / N)
  obtain ⟨shakeFoot, coverShake⟩ := commonEnrollmentFootprint
    (fun d shakeKeys => ∃ foot : Finset ByteArray, ∀ keys, foot ⊆ keys → boundAt d shakeKeys keys) point
  refine ⟨shakeFoot, fun shakeKeys inclShake => ?_⟩
  obtain ⟨ft, covers⟩ := commonEnrollmentFootprint (fun d keys => boundAt d shakeKeys keys)
    (coverShake shakeKeys inclShake)
  refine ⟨ft, fun keys incl => ?_⟩
  rw [runMixedPublic_registerSchema_first]
  exact averageEnrollmentQuadratic ($ᵗ BindingDigest) seeded (fun d => trials d shakeKeys keys)
    Q N cost err Qone Nnonneg costNonneg (fun d _ => covers keys incl d)

/-- Lift the per-schema-reply bounds for the original provisioned reader to a
    verifier which actually queries its public SHA table to name the schema.
    All six break experiments sample the same schema distribution. Their
    finite query footprints may depend on the sampled reply. -/
theorem registeredSchema_public_quadratic
    (address : ByteArray) (payload : BindingDigest → ByteArray) (issuers : BindingDigest → Nat → Issuer BLSScalar G1 L)
    (read : ∀ d a, (issuers d a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ d a, (issuers d a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client Out)
    (trials : BindingDigest → Finset ByteArray → Finset ByteArray → EnrollmentTrials)
    (Q N cost : ℝ) (err : ℝ≥0∞) (Qone : 1 ≤ Q) (Nnonneg : 0 ≤ N) (costNonneg : 0 ≤ cost) :
    let mixed := fun d => mixedRandomProvisionedRead (payload d) (issuers d) (read d) width signedIndex (pre d) (wallet d)
    let seeded := fun d => runMixedPublic (mixed d) (Function.update (fun _ => none) address (some d))
    (∀ d, ∃ shakeFoot : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, shakeFoot ⊆ shakeKeys →
      ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      let p := (adv (seeded d)).toReal
      let g := trials d shakeKeys keys
      p ^ 2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + p / N)) →
    ∃ shakeFoot : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, shakeFoot ⊆ shakeKeys →
      ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      let p := (adv (runMixedPublic
        (MixedPublicReads.query (.inl (.inr address)) >>= mixed) (fun _ => none))).toReal
      let g := EnrollmentTrials.average ($ᵗ BindingDigest) (fun d => trials d shakeKeys keys)
      p ^ 2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + p / N) :=
  queriedSchema_public_quadratic address _ trials Q N cost err Qone Nnonneg costNonneg

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
