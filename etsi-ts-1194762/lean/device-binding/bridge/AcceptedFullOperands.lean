-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AcceptedBbsProjection

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript

set_option maxRecDepth 10000
set_option maxHeartbeats 2300000

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)
variable (configs : List FullEnvelopeCredentialConfig)

private def sourceEnvelope (base : BbsEphRequest limbs coreCount L) (configs : List FullEnvelopeCredentialConfig) :
    DecoratedEnvelope :=
  fun wire => buildFullEnvelope base.scope.context configs base.scope.pluginIds wire.1 wire.2

local notation "FullEnvelope" => sourceEnvelope base configs
local notation "Positions" => List.map FullEnvelopeCredentialConfig.disclosedIndexes configs

/-- The selected witness comes from the actual full source framing, the
    selected source BBS checks, and the original source EPH comparisons.
    The concrete native parser result, its observation and the target
    implication are derived. -/
theorem PreparedSelectedSource.of_fullSourceFrames
    (valid : base.transfer.Valid) (pk : family.issuerModel.PK) (n : Nonce)
    (raw : DecoratedWire) (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (message : ByteArray)
    (scope : FullEnvelopeRegisteredScope (family.registration.atNonce (family.nonce n)).native configs)
    (configValid : scope.config.check = true)
    (built : FullEnvelope raw = some (supplyEnvelope FullEnvelope raw).1.envelope)
    (issuer : (family.fallback n).configuredPublicKey family.bp2 = pk)
    {credential : PresentationCredential} {values : List Nat}
    (valuesAt : raw.2[base.layout.credentialIndex]? = some values)
    (wire : CanonicalSelectedBbsReadback
      ((family.registration.atNonce (family.nonce n)).withOutputDisclosures
        (disclosureMapFromOutput base.scope.disclosureIndexes credential.disclosed values)).native
      (supplyEnvelope FullEnvelope raw).1.envelope raw.1)
    (credentialEq : wire.credential = credential)
    (scalarEq : wire.disclosures = base.scope.disclosureIndexes.zip (values.map fun n : Nat => (n : BLSScalar)))
    {Bls Tom E2 SourceGT : Type}
    (primitive : EphSourcePrimitiveInterpretation Bls Tom)
    (deployment : EphSourceRegistration primitive profile limbs base.transfer base.layout.params base.pedersen)
    (width : deployment.width = base.layout.deviceAttribute.bits)
    (source : SourceEphPrepared Bls Tom limbs base.transfer.reps)
    (origin : source.SourceWireOrigin
      (r := ((family.registration.atNonce (family.nonce n)).withOutputDisclosures
        (disclosureMapFromOutput base.scope.disclosureIndexes credential.disclosed values)).native) wire primitive deployment)
    (schemaWidth : wire.selected.credential.core.schemaWidth = L)
    (observed : source.PublicOrigin
      (r := ((family.registration.atNonce (family.nonce n)).withOutputDisclosures
        (disclosureMapFromOutput base.scope.disclosureIndexes credential.disclosed values)).native)
      (table source.message) (fixedDeviceAnswer table shake profile limbs base.transfer.reps base.transfer.bc
        (valid.challengeMax.trans (by decide)) (source.message, source.proof.frame.wire.tail)))
    (outcomes : (source.comparisons
      (r := ((family.registration.atNonce (family.nonce n)).withOutputDisclosures
        (disclosureMapFromOutput base.scope.disclosureIndexes credential.disclosed values)).native)
      primitive.bls primitive.tom).Holds primitive.tom.identity)
    (target : source.message = message)
    (domain : BLSScalar) (domainRead : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some domain)
    (generators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
        (fun point => point != 0 && point != base.generators.P1)) = true ∧
      (base.generators.Q1 :: List.ofFn base.generators.H).Nodup)
    (src : CD7RecomputeInterpretation Bls) (encode : Bls → Octets)
    (codec : CD5SourceCodecInterpretation src)
    (hEncode : ∀ p, encode p = serializeG1 (src.point p))
    (pairing : BlsPairingInterpretation Bls E2 SourceGT PairingTarget)
    (g1 : pairing.g1 = src.point) (pair : pairing.pair = family.pairing)
    (sourceIssuer : E2) (issuerPoint : pairing.g2 sourceIssuer = base.issuer)
    (bp2Point : pairing.g2 pairing.sourceBP2 = family.bp2)
    (bbs : AcceptedBbsSourceProjection src encode codec pairing sourceIssuer table credential L coreCount)
    (generatorRows : bbs.rows.nativeGenerators src.point = base.generators)
    (pedersenRows : bbs.rows.nativePedersen src.point = base.pedersen)
    (domainRow : bbs.rows.domain = domain.val)
    (disclosureRows : bbs.rows.nativeDisclosed = base.scope.disclosureIndexes.zip (values.map fun n : Nat => (n : BLSScalar)))
    (indexRows : bbs.rows.indexes = base.layout.layout.indexes)
    (headerRow : bbs.rows.header = framePresentationHeader (octets (family.nonceBytes n)) base.scope.context) :
    Nonempty (family.PreparedSelectedSource (profile := profile) FullEnvelope Positions valid
      base.layout.deviceAttribute.bits pk n raw table shake message Bls Tom) := by
  let chosen := family.registration.atNonce (family.nonce n)
  have builtEnvelope : (FullEnvelope raw).isSome = true := by rw [built]; rfl
  have domainWire : base.hashToScalar bbsDomainDst
      (bbsDomainPayload wire.selected.credential.issuerPk wire.selected.credential.header base.generators) = some domain := by
    rw [wire.issuer, wire.header]
    exact domainRead
  obtain ⟨read, _, originalCredential, originalValues, _⟩ := readDecoratedBbsEphOutput_of_fullEnvelopeFrames
    (raw := supplyEnvelope FullEnvelope raw) chosen scope built valuesAt wire credentialEq scalarEq (origin.native schemaWidth).frame domain generators domainWire
  rcases read with ⟨presentation, readCredential, readValues, output, hPresentation, hCredential, hPositions, hValues,
    hRows, hBytes, hScalars⟩
  dsimp only at originalCredential originalValues
  subst readCredential
  subst readValues
  let retained : DecoratedBbsEphRead chosen.native Positions (supplyEnvelope FullEnvelope raw) :=
    ⟨presentation, credential, values, output, hPresentation, hCredential, hPositions, hValues, hRows, hBytes, hScalars⟩
  have inputEq : output.presentation = raw.1 := (retained.original_bytes_and_disclosures).2.1
  have presented : readAnnexPresentation base.scope.disclosureCounts base.scope.pluginIds raw.1 =
      some output.retained.presentation := by
    rw [← inputEq]
    exact output.retained.presentationRead
  have distinct := Option.some.inj (presented.symm.trans wire.presentationRead)
  have actualAt := output.retained.credentialAt
  rw [distinct] at actualAt
  have original := (Option.some.inj (actualAt.symm.trans wire.credentialAt)).trans credentialEq
  have actualDomain : output.bbs.statement.domain = domain :=
    (output.configuredDomain_eq_iff domain).mp domainRead
  have actualIssuer : pairing.g2 sourceIssuer = output.retained.retained.2.issuer := by
    obtain ⟨_, _, decodedIssuer, _⟩ := readBbsVerifierInput_original output.bbsRead
    exact issuerPoint.trans (output.issuer.symm.trans decodedIssuer)
  have disclosedFit : credential.disclosed.length ≤ L := by
    rw [← credentialEq]
    exact wire.disclosedWidth
  have committedFit : coreCount ≤ L - credential.disclosed.length := by
    rw [← credentialEq]
    exact wire.committedWidth
  obtain ⟨words, parsed, acceptedPair, challenge⟩ := bbs.atRead original hEncode g1 output.bbsRead
    generatorRows pedersenRows (domainRow.trans (congrArg ZMod.val actualDomain).symm)
    (disclosureRows.trans hScalars.symm) indexRows headerRow disclosedFit committedFit base.width family.bp2 actualIssuer bp2Point
  have pairCheck : family.pairing (words.firstPoints 0) output.retained.retained.2.issuer =
      family.pairing (words.firstPoints 1) family.bp2 := by rw [pair] at acceptedPair; exact acceptedPair
  obtain ⟨ordered, separate⟩ := scope.indexShape configValid
  exact ⟨PreparedSelectedSource.of_fixedSource family FullEnvelope Positions valid pk n raw table shake message
    retained builtEnvelope issuer ordered separate wire primitive deployment width source origin schemaWidth observed outcomes
    words parsed pairCheck challenge target⟩

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.PreparedSelectedSource.of_fullSourceFrames
