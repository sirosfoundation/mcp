-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DecoratedPreparedSource
import DecoratedSourceAuthentication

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

/-- Operands and byte origins available on an accepted source execution.
    The target is the returned source message and later becomes the
    argument to the physical signing log's freshness test. -/
structure PreparedSelectedSource (envelope : DecoratedEnvelope) (positions : DisclosurePositions)
    (valid : base.transfer.Valid) (width : Nat) (pk : family.issuerModel.PK) (n : Nonce)
    (raw : DecoratedWire) (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (message : ByteArray) (Bls Tom : Type) where
  retained : DecoratedBbsEphRead (family.registration.atNonce (family.nonce n)).native positions
    (supplyEnvelope envelope raw)
  builtEnvelope : (envelope raw).isSome = true
  nonce : (DeviceCanonicalCodecs.Stmt.decoded (family.decoratedWireVerifier envelope positions n).codec
    retained.output.retained.retained.2.statement).nonce = family.nonceBytes n
  registration : DeviceRegistrationMatches width limbs
    (family.decoratedWireVerifier envelope positions n).codec.request.params profile base.transfer
  issuer : let v := family.decoratedWireVerifier envelope positions n
    v.core.pk ((v.scalar 0).statement raw) = pk
  ordered : ((List.ofFn base.layout.layout.indexes).map Fin.val).Pairwise (· < ·)
  separate : ∀ i, base.layout.layout.indexes i ∉ base.scope.disclosureIndexes
  wire : CanonicalSelectedBbsReadback
    (retained.outputRegistration (family.registration.atNonce (family.nonce n))).native
    (supplyEnvelope envelope raw).1.envelope raw.1
  source : SourceEphPrepared Bls Tom limbs base.transfer.reps
  bls : BlsTransferInterpretation Bls
  tom : TomLinkInterpretation Tom
  origin : source.WireOrigin (r := (retained.outputRegistration
    (family.registration.atNonce (family.nonce n))).native) wire bls tom
  observed : let v := family.decoratedWireVerifier envelope positions n
    let obs := fixedObservation (profile := profile) base.pedersen v table shake
      (family.decoratedWireParsed envelope positions n) raw
    source.PublicOrigin (r := (retained.outputRegistration
      (family.registration.atNonce (family.nonce n))).native) obs.inner (wireDeviceAnswer (profile := profile) valid obs)
  checked : source.Checks (r := (retained.outputRegistration (family.registration.atNonce (family.nonce n))).native) bls tom
  words : BbsProofWords (L - retained.output.retained.credential.disclosed.length) coreCount
  parsed : readBbsProofWords L retained.output.retained.credential.disclosed.length coreCount
    retained.output.retained.credential.bbsProof = some words
  pairing : family.pairing (words.firstPoints 0) retained.output.retained.retained.2.issuer =
    family.pairing (words.firstPoints 1) family.bp2
  challenge : bbsChallengeReplyAt table
    (canonicalCD7.challengePreimage serializeG1 (wireCD7Inputs base.generators base.pedersen
      retained.output.bbs.statement.domain retained.output.retained.credentialMatch.disclosures base.layout.layout.indexes words
      (framePresentationHeader (octets (family.nonceBytes n)) base.scope.context))) = words.nativeProof.c
  target : source.message = message

/-- The selected verifier returns the source target on the original
    public observation. -/
theorem PreparedSelectedSource.reads_target {envelope : DecoratedEnvelope} {positions : DisclosurePositions}
    {valid : base.transfer.Valid} {width : Nat} {pk : family.issuerModel.PK} {n : Nonce}
    {raw : DecoratedWire} {table : ByteArray → BindingDigest} {shake : ByteArray → Prefix128}
    {message : ByteArray} {Bls Tom : Type}
    (ready : family.PreparedSelectedSource (profile := profile) envelope positions valid width pk n raw table shake message Bls Tom) :
    evalVerifierReads table shake (family.concreteDecoratedWireRead (profile := profile) envelope positions
      valid width pk n raw) = some message :=
  (family.concreteDecoratedWireRead_of_preparedSource (profile := profile) envelope positions valid width pk n raw table shake
    ready.retained ready.builtEnvelope ready.nonce ready.registration ready.issuer ready.ordered ready.separate ready.wire
    ready.source ready.bls ready.tom ready.origin ready.observed ready.checked ready.words ready.parsed ready.pairing
    ready.challenge).trans (congrArg some ready.target)

section

variable (base)
variable [SampleableType Nonce]
variable (sourceFamily : ∀ a,
  ConfiguredRawFamily (requestWithProvisionedDomain base a) template Nonce K PairingTarget)

/-- A full read-only verifier can use the registered raw numerical bound
    by supplying only its accepted prepared operands on the actual
    provisioned public world. The exact-target selected read is a
    consequence of those operands. -/
theorem provisioned_prepared_source_authentication
    (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (sameNonce : ∀ a n, (sourceFamily a).nonceBytes n = (sourceFamily 0).nonceBytes n)
    (credentials : List FullEnvelopeCredentialConfig)
    (registeredCounts : credentials.map (·.disclosedIndexes.length) = base.scope.disclosureCounts)
    (readFull : ∀ a, (sourceFamily a).issuerModel.PK → Nonce → DecoratedWire →
      OracleComp VerifierReads (Option ByteArray))
    (prepared : ∀ a (pk : (sourceFamily a).issuerModel.PK) n table shake raw message,
      a = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag)) →
      evalVerifierReads table shake (readFull a pk n raw) = some message →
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
  apply provisioned_decorated_source_authentication (profile := profile) base sourceFamily pad valid bitsMatch paramsMatch
    sameNonce credentials registeredCounts readFull _ pre wallet fallback qH qG s
    signBudget shaBudget shakeBudget ht hx T U hb V
  intro a pk n table shake raw message provisioned accepted
  obtain ⟨Bls, Tom, ⟨source⟩⟩ := prepared a pk n table shake raw message provisioned accepted
  exact PreparedSelectedSource.reads_target (sourceFamily a) source

end

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.PreparedSelectedSource.reads_target
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.provisioned_prepared_source_authentication
