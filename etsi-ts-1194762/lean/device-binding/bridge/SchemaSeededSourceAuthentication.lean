-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import SchemaSeedRegistration
import OriginalAcceptedSourceRead
import DeviceBinding.RegisteredSchemaAuthentication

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

variable (schema : SchemaSeedRegistration base template)
variable [SampleableType Nonce]
variable (sourceFamily : ∀ a, ConfiguredRawFamily
  (requestWithProvisionedDomain schema.requestBase a) schema.request Nonce K PairingTarget)

/-- The six-game bound for the raw reader on the registered schema reply. -/
abbrev schemaNamedRawAuthenticationBound
    (pad : Fin 2 → ByteArray) (valid : (schema.requestBase).transfer.Valid)
    (bitsMatch : (schema.requestBase).layout.deviceAttribute.bits = (schema.requestBase).transfer.bx)
    (paramsMatch : (schema.requestBase).layout.params = deviceParamsBytes profile (schema.requestBase).transfer)
    (credentials : List FullEnvelopeCredentialConfig)
    (readFull : ∀ a, (sourceFamily a).issuerModel.PK → Nonce → ByteArray →
      OracleComp VerifierReads (Option ByteArray))
    (pre : ∀ a, (sourceFamily a).issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client ByteArray) (fallback : ByteArray)
    (qH qG s : Nat)
    (ht hx T U hb V : Nat) : Prop :=
    let payload := bytes (configuredDomainPayload (schema.requestBase))
    let signedIndex := (schema.requestBase).layout.layout.limbsSignedIndex
    let schemaWidth := (schema.requestBase).layout.deviceAttribute.bits
    let width := (nonceFamily_enrollmentConfig (schema.requestBase) profile valid bitsMatch paramsMatch).1.2.1
    let issuers := fun a => (sourceFamily a).issuerModel
    let positions := credentials.map (·.disclosedIndexes)
    let envelope := fun (raw : DecoratedWire) =>
      buildFullEnvelope (schema.requestBase).scope.context credentials (schema.requestBase).scope.pluginIds raw.1 raw.2
    let original := fun a => (sourceFamily a).decoratedWireVerifier envelope positions
    let verifier := fun a n => (sourceFamily a).padDecoratedWire pad (original a n)
    let parsed := fun a n => (sourceFamily a).padDecoratedWireParsed pad ((sourceFamily a).decoratedWireParsed envelope positions n)
    let encodeNonce := (sourceFamily 0).nonceBytes
    let plan := fun (raw : ByteArray) => (fullEnvelopePlan credentials (schema.requestBase).scope.pluginIds raw).getD []
    let pack := fun (raw : ByteArray) (mapped : List (List Nat)) => (raw, mapped)
    let charged := fun st n Q => publishedDisclosureWallet plan pack (wallet st n Q)
    let padded := fun st n Q => padWallet pad (charged st n Q)
    let roles := Fintype.card (PARoles profile)
    let cost := qH + 3*(schema.requestBase).scope.disclosureCounts.sum + 6 + registeredVerifierShaCharge profile limbs (schema.requestBase).transfer.reps
    let publicErr := selectedEnrollmentPublicError limbs (schema.requestBase).transfer.reps (schema.requestBase).transfer.bc cost roles ht hx T U hb V
    let err := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + provisionedEnrollmentCollisionLossFromOne limbs cost roles T U V
    let actual := mixedRandomProvisionedRead payload issuers readFull width signedIndex pre wallet
    let p := (adv (runMixedPublic actual schema.cache)).toReal
    ∃ shakeFootprint : Finset ByteArray, ∀ shakeKeys : Finset ByteArray, shakeFootprint ⊆ shakeKeys →
    ∃ shaFootprint : Finset ByteArray, ∀ shaKeys : Finset ByteArray, shaFootprint ⊆ shaKeys →
      let g := EnrollmentTrials.average ($ᵗ (↥shakeKeys → Prefix128)) (fun e =>
        EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun k : EnrollmentSecret =>
          (provisionedEnrollmentTrials (profile := profile) (schema.requestBase).pedersen payload shaKeys issuers verifier parsed encodeNonce
            tomGT tomHT valid schemaWidth k.val (exteriorShakeTable shakeKeys e) (signingKeyEnrollment (schema.requestBase).transfer.bx width k)
            signedIndex pre padded fallback T U V (schema.requestBase).generators
            (fun x => Function.update (bbsOutsideBytes x) schema.address schema.digest)).named))
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + p / (2^128 : Nat))

/-- On the registered schema reply, any accepted raw read may be used
    when the concrete selected reader returns that same target on the
    genuine public table and provisioned issuer domain. -/
theorem provisioned_schema_named_raw_read_authentication
    (pad : Fin 2 → ByteArray) (valid : (schema.requestBase).transfer.Valid)
    (bitsMatch : (schema.requestBase).layout.deviceAttribute.bits = (schema.requestBase).transfer.bx)
    (paramsMatch : (schema.requestBase).layout.params = deviceParamsBytes profile (schema.requestBase).transfer)
    (sameNonce : ∀ a n, (sourceFamily a).nonceBytes n = (sourceFamily 0).nonceBytes n)
    (credentials : List FullEnvelopeCredentialConfig)
    (registeredCounts : credentials.map (·.disclosedIndexes.length) = (schema.requestBase).scope.disclosureCounts)
    (readFull : ∀ a, (sourceFamily a).issuerModel.PK → Nonce → ByteArray →
      OracleComp VerifierReads (Option ByteArray))
    (sameTarget : ∀ a (k : K) n table shake raw message,
      table schema.address = schema.digest →
      a = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload schema.requestBase)) issuerDomainTag)) →
      evalVerifierReads table shake (readFull a ((sourceFamily a).issuerModel.pk k) n raw) = some message →
      evalVerifierReads table shake ((sourceFamily a).originalWireSelectedRead (profile := profile)
        credentials valid ((sourceFamily a).issuerModel.pk k) n raw) = some message)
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
    schemaNamedRawAuthenticationBound (profile := profile) schema sourceFamily pad valid bitsMatch paramsMatch credentials readFull
      pre wallet fallback qH qG s ht hx T U hb V := by
  unfold schemaNamedRawAuthenticationBound
  intro payload signedIndex schemaWidth width issuers positions envelope original verifier parsed encodeNonce
    plan pack charged padded roles cost publicErr err actual p
  let guarded := fun a pk n => guardPublishedRows plan (readFull a pk n)
  let selected := fun a k n (trace : InnerDigestNative.Observation DecoratedWire limbs schema.requestBase.transfer.reps × SigningLog) =>
    (sourceFamily a).decoratedWireChecks (profile := profile) (original a n) valid schemaWidth
      ((sourceFamily a).nonceBytes n) ((sourceFamily a).issuerModel.pk k) trace.1 trace.2
  have fits := (nonceFamily_enrollmentConfig schema.requestBase profile valid bitsMatch paramsMatch).2
  obtain ⟨outsideDevice, outsideBbs⟩ := schema.router_misses fits
  have entries (raw : ByteArray) : disclosureCount (plan raw) ≤ schema.requestBase.scope.disclosureCounts.sum :=
    fullEnvelopePlan_count_le credentials schema.requestBase.scope.pluginIds raw
      schema.requestBase.scope.disclosureCounts.sum (congrArg List.sum registeredCounts).le
  have budget (d : EnrollmentSecret) (st : State) (n : Nonce) :=
    publishedDisclosureWallet_budget plan pack (wallet st n (d.val • p256Generator))
      qH qG s schema.requestBase.scope.disclosureCounts.sum
      (shaBudget d st n) (shakeBudget d st n) (signBudget d st n) entries
  obtain ⟨foot, bound⟩ := random_provisioned_read_authentication_lazyPublic_from_one (profile := profile)
    schema.requestBase.pedersen payload pad fits issuers original
    (fun a => (sourceFamily a).decoratedWireParsed envelope positions)
    verifier parsed encodeNonce guarded selected tomGT tomHT valid schemaWidth width signedIndex pre charged fallback
    (qH + 3*schema.requestBase.scope.disclosureCounts.sum) qG s
    (fun d st n => (budget d st n).2.2) (fun d st n => (budget d st n).1) (fun d st n => (budget d st n).2.1)
    ht hx T U hb V schema.requestBase.generators (fun _ _ => rfl)
    (fun a n o _ => (sourceFamily a).decoratedWireDomOK envelope positions n o.1)
    (fun a n o _ => (sourceFamily a).decoratedWireCoreDecoded envelope positions n o.1)
    (fun a _ n o _ _ => (sourceFamily a).decoratedWirePositions envelope positions n o.1)
    (fun a _ n o _ => (sourceFamily a).decoratedWireFramed envelope positions n o.1.output.1)
    schema.address schema.digest
    (by
      intro a k n table sh raw log _ _
      rw [show encodeNonce n = (sourceFamily a).nonceBytes n from (sameNonce a n).symm]
      exact (sourceFamily a).decoratedFixedScore (profile := profile) (original a n)
        ((sourceFamily a).decoratedWireParsed envelope positions n) pad valid schemaWidth
        ((sourceFamily a).nonceBytes n) k table sh raw log)
    (by
      intro a k n table sh raw log message seedHit provisioned accepts fresh
      have result := guardPublishedRows_accepted plan (readFull a ((issuers a).pk k) n) table sh raw message accepts
      have target := sameTarget a k n table sh raw.1 message seedHit provisioned result.2
      change evalVerifierReads table sh (readAfterDisclosurePublication plan Prod.mk
        ((sourceFamily a).concreteDecoratedWireRead (profile := profile) envelope positions
          valid schemaWidth ((issuers a).pk k) n) raw.1) = some message at target
      rw [evalReadAfterDisclosurePublication] at target
      exact (sourceFamily a).concreteDecoratedWireRead_sound (profile := profile) envelope positions
        valid schemaWidth k n table sh raw log message
        (by simpa only [← result.1, Prod.eta] using target) fresh)
    outsideBbs outsideDevice
  let reduction := mixedRandomProvisionedRead payload issuers guarded width signedIndex pre charged
  have rawLaw := mixedRandomProvisionedRead_guarded_publication payload issuers plan readFull width signedIndex
    pre wallet schema.cache
  have publishLaw := mixedRandomProvisionedRead_publication_law payload issuers plan pack guarded width signedIndex
    pre wallet schema.cache
  have same := (rawLaw.symm.trans publishLaw).prEvent_eq (· = true)
  change adv (runMixedPublic actual schema.cache) = adv (runMixedPublic reduction schema.cache) at same
  have rate : p = (adv (runMixedPublic reduction schema.cache)).toReal := congrArg ENNReal.toReal same
  rw [rate]
  exact ⟨foot, bound⟩

/-- Bound the original verifier for the exact request named by its saved
    schema SHA reply. The original source projections are needed only
    on tables retaining that reply and at the actually published rows. -/
theorem provisioned_schema_named_original_source_authentication
    (pad : Fin 2 → ByteArray) (valid : (schema.requestBase).transfer.Valid)
    (bitsMatch : (schema.requestBase).layout.deviceAttribute.bits = (schema.requestBase).transfer.bx)
    (paramsMatch : (schema.requestBase).layout.params = deviceParamsBytes profile (schema.requestBase).transfer)
    (sameNonce : ∀ a n, (sourceFamily a).nonceBytes n = (sourceFamily 0).nonceBytes n)
    (credentials : List FullEnvelopeCredentialConfig)
    (registeredCounts : credentials.map (·.disclosedIndexes.length) = (schema.requestBase).scope.disclosureCounts)
    (readFull : ∀ a, (sourceFamily a).issuerModel.PK → Nonce → ByteArray →
      OracleComp VerifierReads (Option ByteArray))
    {Bls Tom E2 SourceGT : Type}
    (fixed : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L)
    (binding : ∀ a, (sourceFamily a).OriginalSourceBinding (profile := profile) credentials fixed)
    (sourceProjections : ∀ a (k : K) n table shake raw message,
      table schema.address = schema.digest →
      a = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload (schema.requestBase))) issuerDomainTag)) →
      raw.2 = publishedRowsAt
        (fun bytes => (fullEnvelopePlan credentials (schema.requestBase).scope.pluginIds bytes).getD []) table shake raw.1 →
      evalVerifierReads table shake (readFull a ((sourceFamily a).issuerModel.pk k) n raw.1) = some message →
      Nonempty (OriginalAcceptedSource (binding a) ((sourceFamily a).issuerModel.pk k) n raw table shake message))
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
    schemaNamedRawAuthenticationBound (profile := profile) schema sourceFamily pad valid bitsMatch paramsMatch credentials readFull
      pre wallet fallback qH qG s ht hx T U hb V :=
  provisioned_schema_named_raw_read_authentication (profile := profile) schema sourceFamily
    pad valid bitsMatch paramsMatch sameNonce credentials registeredCounts readFull
    (by
      intro a k n table shake raw message hit provisioned accepted
      obtain ⟨source⟩ := sourceProjections a k n table shake
        (raw, publishedRowsAt
          (fun bytes => (fullEnvelopePlan credentials schema.requestBase.scope.pluginIds bytes).getD [])
          table shake raw) message hit provisioned rfl accepted
      exact source.reads_original_wire valid a (requestWithProvisionedDomain_hash schema.requestBase a) provisioned)
    pre wallet fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V

end

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.provisioned_schema_named_original_source_authentication

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.provisioned_schema_named_raw_read_authentication
