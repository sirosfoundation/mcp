-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DecoratedProvisionedAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable (base : BbsEphRequest limbs coreCount L)
variable {State Nonce K PairingTarget : Type}
variable {template : AnnexPresentationRequest}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable [SampleableType Nonce]
variable (family : ∀ a, ConfiguredRawFamily (requestWithProvisionedDomain base a) template Nonce K PairingTarget)

/-- An interpreted full verifier may perform its own public reads and
    veto checks after disclosure publication. On each accepted run it
    returns the same retained message as the selected registered read on
    that public table. Freshness uses the physical signing log of the
    raw-wallet run, and the bound is stated for full-source acceptance. -/
theorem provisioned_decorated_source_authentication
    (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (sameNonce : ∀ a n, (family a).nonceBytes n = (family 0).nonceBytes n)
    (credentials : List FullEnvelopeCredentialConfig)
    (registeredCounts : credentials.map (·.disclosedIndexes.length) = base.scope.disclosureCounts)
    (readFull : ∀ a, (family a).issuerModel.PK → Nonce → DecoratedWire →
      OracleComp VerifierReads (Option ByteArray))
    (sameTarget : ∀ a (pk : (family a).issuerModel.PK) n table shake raw message,
      a = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag)) →
      evalVerifierReads table shake (readFull a pk n raw) = some message →
      evalVerifierReads table shake ((family a).concreteDecoratedWireRead (profile := profile)
        (fun wire => buildFullEnvelope base.scope.context credentials base.scope.pluginIds wire.1 wire.2)
        (credentials.map (·.disclosedIndexes)) valid base.layout.deviceAttribute.bits pk n raw) = some message)
    (pre : ∀ a, (family a).issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client ByteArray) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ (k : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (k.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet st n (k.val • p256Generator))
      clientShaCharge qH)
    (shakeBudget : ∀ (k : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) :
    let payload := bytes (configuredDomainPayload base)
    let signedIndex := base.layout.layout.limbsSignedIndex
    let schemaWidth := base.layout.deviceAttribute.bits
    let width := (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).1.2.1
    let issuers := fun a => (family a).issuerModel
    let positions := credentials.map (·.disclosedIndexes)
    let envelope := fun (raw : DecoratedWire) =>
      buildFullEnvelope base.scope.context credentials base.scope.pluginIds raw.1 raw.2
    let original := fun a => (family a).decoratedWireVerifier envelope positions
    let verifier := fun a n => (family a).padDecoratedWire pad (original a n)
    let parsed := fun a n => (family a).padDecoratedWireParsed pad ((family a).decoratedWireParsed envelope positions n)
    let encodeNonce := (family 0).nonceBytes
    let plan := fun (raw : ByteArray) => (fullEnvelopePlan credentials base.scope.pluginIds raw).getD []
    let pack := fun (raw : ByteArray) (mapped : List (List Nat)) => (raw, mapped)
    let charged := fun st n Q => publishedDisclosureWallet plan pack (wallet st n Q)
    let padded := fun st n Q => padWallet pad (charged st n Q)
    let roles := Fintype.card (PARoles profile)
    let cost := qH + 3*base.scope.disclosureCounts.sum + 6 + registeredVerifierShaCharge profile limbs base.transfer.reps
    let publicErr := selectedEnrollmentPublicError limbs base.transfer.reps base.transfer.bc cost roles ht hx T U hb V
    let err := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + provisionedEnrollmentCollisionLoss limbs cost roles T U V
    let actual := mixedRandomProvisionedRead payload issuers
      (fun a pk n => readAfterDisclosurePublication plan pack (readFull a pk n)) width signedIndex pre wallet
    let p := (adv (runMixedPublic actual (fun _ => none))).toReal
    ∃ shakeFootprint : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, shakeFootprint ⊆ shakeKeys →
    ∃ shaFootprint : Finset ByteArray, ∀ shaKeys : Finset ByteArray, shaFootprint ⊆ shaKeys →
      let g := EnrollmentTrials.average ($ᵗ (↥shakeKeys → Prefix128)) (fun e =>
        EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun k : EnrollmentSecret =>
          (provisionedEnrollmentTrials (profile := profile) base.pedersen payload shaKeys issuers verifier parsed encodeNonce
            tomGT tomHT valid schemaWidth k.val (exteriorShakeTable shakeKeys e) (signingKeyEnrollment base.transfer.bx width k)
            signedIndex pre padded fallback T U V base.generators).named))
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + p / (2^128 : Nat)) := by
  intro payload signedIndex schemaWidth width issuers positions envelope original verifier parsed encodeNonce plan pack
  let selected := fun a k n (trace : InnerDigestNative.Observation DecoratedWire limbs base.transfer.reps × SigningLog) =>
    (family a).decoratedWireChecks (profile := profile) (original a n) valid schemaWidth
      ((family a).nonceBytes n) ((family a).issuerModel.pk k) trace.1 trace.2
  apply random_provisioned_read_authentication_disclosurePublication (profile := profile) base.pedersen payload pad
    (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).2
    issuers original (fun a => (family a).decoratedWireParsed envelope positions) verifier parsed encodeNonce
    plan pack readFull selected tomGT tomHT valid schemaWidth width signedIndex pre wallet fallback
    qH qG s base.scope.disclosureCounts.sum
    (fun raw => fullEnvelopePlan_count_le credentials base.scope.pluginIds raw base.scope.disclosureCounts.sum
      (congrArg List.sum registeredCounts).le)
    signBudget shaBudget shakeBudget ht hx T U hb V base.generators
    (fun _ _ => rfl)
    (fun a n o _ => (family a).decoratedWireDomOK envelope positions n o.1)
    (fun a n o _ => (family a).decoratedWireCoreDecoded envelope positions n o.1)
    (fun a _ n o _ _ => (family a).decoratedWirePositions envelope positions n o.1)
    (fun a _ n o _ => (family a).decoratedWireFramed envelope positions n o.1.output.1)
  · intro a k n table sh raw log _
    rw [show encodeNonce n = (family a).nonceBytes n from (sameNonce a n).symm]
    exact (family a).decoratedFixedScore (profile := profile) (original a n)
      ((family a).decoratedWireParsed envelope positions n) pad valid schemaWidth
      ((family a).nonceBytes n) k table sh raw log
  · intro a k n table sh raw log m provisioned accepted fresh
    have retained := sameTarget a ((family a).issuerModel.pk k) n table sh raw m provisioned accepted
    exact (family a).concreteDecoratedWireRead_sound (profile := profile) envelope positions
      valid schemaWidth k n table sh raw log m retained fresh

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.provisioned_decorated_source_authentication
