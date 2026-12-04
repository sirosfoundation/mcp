-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryNativeRecovery
import DeviceBinding.AuxiliaryProfileSchedule

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket CanonicalFourSlot

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

def sharesAnchor (a b : Out) : Prop :=
  v.device.statement a = v.device.statement b ∧ v.device.first a = v.device.first b

theorem aligned_device_check (outside : ByteArray → BindingDigest) (GT HT : Tom) (valid : cfg.Valid)
    (a : Out) (b : Obs) (same : sharesAnchor pg v a b.output)
    (verified : commonDeviceChecks (profile := profile) pg v outside GT HT valid b) :
    nativeDeviceChecks p256_order_annihilates (InnerDigestSigning.p256Representative ∘ outside) pg GT HT
      (v.codec.nativeStatement (v.device.statement a) cfg.bx)
      (⟨v.codec.nativeFirst (v.device.statement a) (v.device.first a),v.device.response b.output⟩,
       (b.binding,observationWords profile (valid.challengeMax.trans (by decide)) b)) := by
  rw [same.1,same.2]
  exact verified

def observationAnswer (profile : Profile) (valid : cfg.Valid) (o : Obs) :=
  (o.binding,observationWords profile (valid.challengeMax.trans (by decide)) o)

/-- The exact enrollment outcome on selected observations. The auxiliary
response vector is assembled only at the local verification interface. -/
def observedRecovery (outside : ByteArray → BindingDigest) (GT HT : Tom) (valid : cfg.Valid)
    (a b link point : Obs) (transfer : Fin limbs → Obs) (i : SMRound) (Q : P256Point) (core : DeviceOpenings)
    (diff : ∀ j, ∃ t, ((observationAnswer profile valid a).2.transfer j t) ≠
      ((observationAnswer profile valid (transfer j)).2.transfer j t)) : Prop :=
  let word := fun o => (observationAnswer profile valid o).2
  let response := fun o : Obs => v.device.response o.output
  let original := v.codec.nativeStatement (v.device.statement a.output) cfg.bx
  AuxiliaryChecks.nativeRecoveryOutcome pg (InnerDigestSigning.p256Representative ∘ outside) GT HT original
    (deviceBody pg v a.output).first (word a) (word b)
    (AuxiliaryChecks.words (word a) (word ∘ transfer) (word link) (word point))
    (response a) (response b) (AuxiliaryChecks.responses (response a) (response ∘ transfer)
      (response link) (response point)) diff i Q core

theorem aligned_observations_recover (outside : ByteArray → BindingDigest) (GT HT : Tom) (valid : cfg.Valid)
    (a b link point : Obs) (transfer : Fin limbs → Obs) (i : SMRound) (Q : P256Point) (core : DeviceOpenings) :
    let word := fun o => (observationAnswer profile valid o).2
    let selects := fun o : Obs => sharesAnchor pg v a.output o.output
    let verified := commonDeviceChecks (profile := profile) pg v outside GT HT valid
    let stmt := (v.codec.nativeStatement (v.device.statement a.output) cfg.bx).val
    verified a → selects b → verified b → (∀ j, selects (transfer j) ∧ verified (transfer j)) →
    selects link → verified link → selects point → verified point →
    (diff : ∀ j, ∃ t, (word a).transfer j t ≠ (word (transfer j)).transfer j t) →
    fieldChallenge (word a).link ≠ fieldChallenge (word link).link →
    (word a).smBit i ≠ (word b).smBit i →
    (paChallenge (word a) i ≠ paChallenge (word b) i ∨ paChallenge (word a) i ≠ paChallenge (word point) i) →
    (enrollment : DeviceEnrollment stmt.limbBits Q) → List.Forall₂ (Opens pg) stmt.commitments core →
    core.map (fun op => op.1.val) = enrollment.issuedLimbs →
    observedRecovery (profile := profile) pg v outside GT HT valid a b link point transfer i Q core diff := by
  intro word selects verified stmt orig selB chkB tr selL chkL selP chkP diff dl iBit pa enrollment opened values
  let align := aligned_device_check (profile := profile) pg v outside GT HT valid a.output
  exact AuxiliaryChecks.native_search_at_enrollment pg _ GT HT _ _ (observationAnswer profile valid a)
    (observationAnswer profile valid b) (observationAnswer profile valid link) (observationAnswer profile valid point)
    (fun j => observationAnswer profile valid (transfer j)) _ _ _ _ _ orig (align _ selB chkB)
    (fun j => align _ (tr j).1 (tr j).2) (align _ selL chkL) (align _ selP chkP)
    diff dl i iBit pa Q enrollment core opened values

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
