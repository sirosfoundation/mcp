-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import RawSourcePublication
import DecoratedPreparedAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {State Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)


section

variable (base)
variable [SampleableType Nonce]
variable (sourceFamily : ∀ a,
  ConfiguredRawFamily (requestWithProvisionedDomain base a) template Nonce K PairingTarget)

/-- The original full verifier takes only the original presentation.
    The accepted source operands are needed only at its actual
    reachable disclosure rows on the provisioned public world. The
    guarded reduction has exactly the original verifier's acceptance
    law, including its original physical signing log. -/
theorem provisioned_raw_prepared_source_authentication
    (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (sameNonce : ∀ a n, (sourceFamily a).nonceBytes n = (sourceFamily 0).nonceBytes n)
    (credentials : List FullEnvelopeCredentialConfig)
    (registeredCounts : credentials.map (·.disclosedIndexes.length) = base.scope.disclosureCounts)
    (readFull : ∀ a, (sourceFamily a).issuerModel.PK → Nonce → ByteArray →
      OracleComp VerifierReads (Option ByteArray))
    (prepared : ∀ a (pk : (sourceFamily a).issuerModel.PK) n table shake raw message,
      a = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag)) →
      raw.2 = publishedRowsAt
        (fun bytes => (fullEnvelopePlan credentials base.scope.pluginIds bytes).getD []) table shake raw.1 →
      evalVerifierReads table shake (readFull a pk n raw.1) = some message →
      ∃ (Bls Tom : Type), Nonempty ((sourceFamily a).PreparedSelectedSource (profile := profile)
        (fun wire => buildFullEnvelope base.scope.context credentials base.scope.pluginIds wire.1 wire.2)
        (credentials.map (·.disclosedIndexes)) valid base.layout.deviceAttribute.bits pk n raw table shake message Bls Tom))
    (pre : ∀ a, (sourceFamily a).issuerModel.PK → P256Point →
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
    let issuers := fun a => (sourceFamily a).issuerModel
    let positions := credentials.map (·.disclosedIndexes)
    let envelope := fun (raw : DecoratedWire) =>
      buildFullEnvelope base.scope.context credentials base.scope.pluginIds raw.1 raw.2
    let original := fun a => (sourceFamily a).decoratedWireVerifier envelope positions
    let verifier := fun a n => (sourceFamily a).padDecoratedWire pad (original a n)
    let parsed := fun a n => (sourceFamily a).padDecoratedWireParsed pad ((sourceFamily a).decoratedWireParsed envelope positions n)
    let encodeNonce := (sourceFamily 0).nonceBytes
    let plan := fun (raw : ByteArray) => (fullEnvelopePlan credentials base.scope.pluginIds raw).getD []
    let pack := fun (raw : ByteArray) (mapped : List (List Nat)) => (raw, mapped)
    let charged := fun st n Q => publishedDisclosureWallet plan pack (wallet st n Q)
    let padded := fun st n Q => padWallet pad (charged st n Q)
    let roles := Fintype.card (PARoles profile)
    let cost := qH + 3*base.scope.disclosureCounts.sum + 6 + registeredVerifierShaCharge profile limbs base.transfer.reps
    let publicErr := selectedEnrollmentPublicError limbs base.transfer.reps base.transfer.bc cost roles ht hx T U hb V
    let err := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + provisionedEnrollmentCollisionLoss limbs cost roles T U V
    let actual := mixedRandomProvisionedRead payload issuers readFull width signedIndex pre wallet
    let p := (adv (runMixedPublic actual (fun _ => none))).toReal
    ∃ shakeFootprint : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, shakeFootprint ⊆ shakeKeys →
    ∃ shaFootprint : Finset ByteArray, ∀ shaKeys : Finset ByteArray, shaFootprint ⊆ shaKeys →
      let g := EnrollmentTrials.average ($ᵗ (↥shakeKeys → Prefix128)) (fun e =>
        EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun k : EnrollmentSecret =>
          (provisionedEnrollmentTrials (profile := profile) base.pedersen payload shaKeys issuers verifier parsed encodeNonce
            tomGT tomHT valid schemaWidth k.val (exteriorShakeTable shakeKeys e) (signingKeyEnrollment base.transfer.bx width k)
            signedIndex pre padded fallback T U V base.generators).named))
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + p / (2^128 : Nat)) := by
  intro payload signedIndex schemaWidth width issuers positions envelope original verifier parsed encodeNonce
    plan pack charged padded roles cost publicErr err actual p
  let guarded := fun a pk n => guardPublishedRows plan (readFull a pk n)
  have ready : ∀ a pk n table shake raw message,
      a = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      evalVerifierReads table shake (guarded a pk n raw) = some message →
      ∃ (Bls Tom : Type), Nonempty ((sourceFamily a).PreparedSelectedSource (profile := profile)
        envelope positions valid schemaWidth pk n raw table shake message Bls Tom) := by
    intro a pk n table shake raw message provisioned accepted
    have result := guardPublishedRows_accepted plan (readFull a pk n) table shake raw message accepted
    exact prepared a pk n table shake raw message provisioned result.1 result.2
  have bound := provisioned_prepared_source_authentication (profile := profile) base sourceFamily pad valid bitsMatch paramsMatch
    sameNonce credentials registeredCounts guarded ready pre wallet fallback qH qG s
    signBudget shaBudget shakeBudget ht hx T U hb V
  have law := (mixedRandomProvisionedRead_guarded_publication payload issuers plan readFull width signedIndex
    pre wallet (fun _ => none)).prEvent_eq (· = true)
  have rate := congrArg ENNReal.toReal law
  change (adv (runMixedPublic (mixedRandomProvisionedRead payload issuers
    (fun a pk n => readAfterDisclosurePublication plan pack (guarded a pk n))
    width signedIndex pre wallet) (fun _ => none))).toReal = p at rate
  rw [← rate]
  exact bound

end

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.provisioned_raw_prepared_source_authentication
