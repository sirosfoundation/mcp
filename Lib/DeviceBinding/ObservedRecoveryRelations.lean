-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.NativeRecoveryRelations
import DeviceBinding.AuxiliaryEnrolledSchedule
import DeviceBinding.AuxiliaryPhysicalCandidate

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-- Coefficients computed from the selected physical, link, point-addition and transfer observations. -/
noncomputable def observedOpeningRelations [DecidableEq G1] [DecidableEq Tom] (outside : ByteArray → BindingDigest) (GT HT : Tom) (valid : cfg.Valid)
    (a b link point : Obs) (transfer : Fin limbs → Obs) (i : SMRound) (Q : P256Point) (core : DeviceOpenings)
    (diff : ∀ j, ∃ t, ((observationAnswer profile valid a).2.transfer j t) ≠
      ((observationAnswer profile valid (transfer j)).2.transfer j t)) :
    List TomScalar × List BLSScalar :=
  let word := fun o : Obs => (observationAnswer profile valid o).2
  let response := fun o : Obs => v.device.response o.output
  let original := v.codec.nativeStatement (v.device.statement a.output) cfg.bx
  AuxiliaryChecks.nativeOpeningRelations (cfg := cfg) pg (InnerDigestSigning.p256Representative ∘ outside) GT HT original
    (deviceBody pg v a.output).first (word a) (word b)
    (AuxiliaryChecks.words (word a) (word ∘ transfer) (word link) (word point))
    (response a) (response b) (AuxiliaryChecks.responses (response a) (response ∘ transfer)
      (response link) (response point)) diff i Q core

/-- The signer input in the retained observation gives the physical candidate at the enrolled key.
The two other alternatives return explicit generator relations from these same observations. -/
theorem observedRecovery_candidate_or_relations [DecidableEq G1] [DecidableEq Tom] (outside : ByteArray → BindingDigest) (GT HT : Tom) (valid : cfg.Valid)
    (a b link point : Obs) (transfer : Fin limbs → Obs) (i : SMRound) (Q : P256Point) (core : DeviceOpenings)
    (diff : ∀ j, ∃ t, ((observationAnswer profile valid a).2.transfer j t) ≠
      ((observationAnswer profile valid (transfer j)).2.transfer j t))
    (digest : outside (innerMessage pg v a.output) = a.inner)
    (outcome : observedRecovery (profile := profile) pg v outside GT HT valid a b link point transfer i Q core diff) :
    let coeffs := observedOpeningRelations (profile := profile) pg v outside GT HT valid a b link point transfer i Q core diff
    (∃ sig, (ShakeFork.registeredSearch (profile := profile) pg v valid Q a b).1 = some sig ∧
      SMBitForkCandidateValid p256_order_annihilates Q (signingTarget v.device a.output).presentedK
        (InnerDigestSigning.p256Representative a.inner) sig) ∨
      IsGenRel [GT,HT] coeffs.1 ∨ IsGenRel [pg.Y0,pg.Y1] coeffs.2 := by
  let word := fun o : Obs => (observationAnswer profile valid o).2
  let response := fun o : Obs => v.device.response o.output
  let original := v.codec.nativeStatement (v.device.statement a.output) cfg.bx
  have extracted := AuxiliaryChecks.nativeRecovery_signature_or_relations (cfg := cfg) pg (InnerDigestSigning.p256Representative ∘ outside) GT HT original
    (deviceBody pg v a.output).first (word a) (word b)
    (AuxiliaryChecks.words (word a) (word ∘ transfer) (word link) (word point))
    (response a) (response b) (AuxiliaryChecks.responses (response a) (response ∘ transfer)
      (response link) (response point)) diff i Q core outcome
  intro coeffs
  rcases extracted with physical | breaks
  · left
    obtain ⟨sig,found,verified⟩ := physical
    refine ⟨sig,?_,?_⟩
    · unfold ShakeFork.registeredSearch
      rw [← digest]
      exact found
    · rw [← digest]
      exact verified
  · exact Or.inr breaks
end DeviceBinding.SharedShaReplay.AuxiliaryCommon
