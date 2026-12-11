-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchRuntimeAdmission
import DeviceBinding.AnonymousSearchPickedIssuance

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {L limbs N honest controlled : Nat} (base : BbsEphRequest limbs N L)
local notation "Out" => SelectedOutput base
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ a : BlsG1, pairing a bp2 = 0 → a = 0)
variable (other : Fin 2 → ScalarVerifierPort (SelectedOutput base))
variable (plugins : (i : Fin 2) → ScalarPluginPort (other i) base.pedersen)
variable (ok : SelectedOutput base → Bool)
local notation "I" => (base.issuerSetup bp2).issuerModel keyGen key sign
local notation "V" => verifier base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "tail" => parsedTail base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "Obs" => InnerDigestNative.Observation Out limbs base.transfer.reps
open SharedShaReplay.AuxiliaryTrials Rewinding
/-- The selected BBS and EPH check depends only on fixed public
parameters and the observed wire, digest, and verifier replies. -/
noncomputable def publicAdmission (p : Profile) (valid : base.transfer.Valid) (a : Obs) : Bool :=
  let slot := bbsPort base pairing bp2
  (slot.fs.checks (slot.statement a.output) (slot.proof a.output) &&
    decide (slot.fs.chal (slot.statement a.output) (slot.proof a.output) = a.scalars 0)) &&
  checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative a.inner) base.pedersen
    (observationAnswer p valid a) a.output.2.retained.retained.2.statement a.output.2.retained.retained.2.wire &&
  decide (16 ≤ a.output.1.size)

theorem publicAdmission_eq (p : Profile) (valid : base.transfer.Valid) :
    nativeSearchCheck base I V p (fun _ => true) tomGT tomHT valid = publicAdmission base pairing bp2 p valid := by
  funext a
  have device : localDeviceOK base I V p tomGT tomHT valid a =
      checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative a.inner) base.pedersen
        (observationAnswer p valid a) a.output.2.retained.retained.2.statement a.output.2.retained.retained.2.wire :=
    Bool.eq_iff_iff.mpr (deviceCheck base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok p valid a)
  simp only [nativeSearchCheck, Bool.true_and, publicAdmission,device]
  rfl

end DeviceBinding.AnonymousEnrollment.Search.Runtime
