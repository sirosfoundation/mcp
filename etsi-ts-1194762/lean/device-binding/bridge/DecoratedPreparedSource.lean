-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DecoratedFullEnvelopeSource
import DecoratedObservedBbs
import DeviceBinding.SourceEphAttachment

namespace DeviceBinding.AcceptedTranscript

open SharedShaReplay SharedShaXmd

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {limbs coreCount L : Nat} {profile : Profile}

/-- The prepared source device clauses apply directly to the decorated
    reader's retained output on the same public observation. -/
theorem DecoratedBbsEphRead.preparedEPH {base : BbsEphRequest limbs coreCount L}
    {request : AnnexPresentationRequest} {positions : DisclosurePositions} {raw : DecoratedRawPresentation}
    (registration : AnnexRequestRegistration base request)
    (read : DecoratedBbsEphRead registration.native positions raw)
    (wire : CanonicalSelectedBbsReadback (read.outputRegistration registration).native raw.1.envelope raw.1.presentation)
    {Bls Tom : Type}
    (source : SourceEphPrepared Bls Tom limbs registration.native.transfer.reps)
    (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom)
    (origin : source.WireOrigin (r := (read.outputRegistration registration).native) wire bls tom)
    (inner : BindingDigest)
    (answer : DeviceAnswer profile limbs registration.native.transfer.reps registration.native.transfer.bc)
    (observed : source.PublicOrigin (r := (read.outputRegistration registration).native) inner answer)
    (checked : source.Checks (r := (read.outputRegistration registration).native) bls tom)
    (domain : BLSScalar)
    (generators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
        (fun point => point != 0 && point != base.generators.P1)) = true ∧
      (base.generators.Q1 :: List.ofFn base.generators.H).Nodup)
    (domainRead : base.hashToScalar bbsDomainDst
      (bbsDomainPayload wire.selected.credential.issuerPk wire.selected.credential.header base.generators) = some domain) :
    read.output.retained.retained.2.statement.val = source.message ∧
      checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative inner) base.pedersen answer
        read.output.retained.retained.2.statement read.output.retained.retained.2.wire = true := by
  let bound := read.outputRegistration registration
  obtain ⟨output, readback, message, _, _, eph⟩ :=
    readRegisteredBbsEphOutput_acceptsEPH_of_preparedSource bound wire source bls tom origin inner answer observed
      checked domain generators domainRead
  have exactRead : readRegisteredBbsEphOutput _ request raw.1.envelope raw.1.presentation =
      some ⟨bound, show BbsEphOutput bound.native from read.output⟩ := read.registered_bytes registration
  have same := eq_of_heq (Sigma.mk.inj (Option.some.inj (exactRead.symm.trans readback))).2
  subst output
  exact ⟨message, eph⟩

end DeviceBinding.AcceptedTranscript

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)

/-- Read the original signer target from an accepted prepared source
    execution. The BBS pairing uses the original decoded points and the
    BBS challenge is read at the assembled CD7 public address. The
    supplied EPH clauses run at the fixed observation of the same raw
    output. -/
theorem concreteDecoratedWireRead_of_preparedSource (envelope : DecoratedEnvelope)
    (positions : DisclosurePositions) (valid : base.transfer.Valid) (width : Nat) (pk : family.issuerModel.PK)
    (n : Nonce) (raw : DecoratedWire) (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (retained : DecoratedBbsEphRead (family.registration.atNonce (family.nonce n)).native positions
      (supplyEnvelope envelope raw))
    (builtEnvelope : (envelope raw).isSome = true)
    (nonce : (DeviceCanonicalCodecs.Stmt.decoded (family.decoratedWireVerifier envelope positions n).codec
      retained.output.retained.retained.2.statement).nonce = family.nonceBytes n)
    (registration : DeviceRegistrationMatches width limbs
      (family.decoratedWireVerifier envelope positions n).codec.request.params profile base.transfer)
    (issuer : let v := family.decoratedWireVerifier envelope positions n
      v.core.pk ((v.scalar 0).statement raw) = pk)
    (ordered : ((List.ofFn base.layout.layout.indexes).map Fin.val).Pairwise (· < ·))
    (separate : ∀ i, base.layout.layout.indexes i ∉ base.scope.disclosureIndexes)
    (wire : CanonicalSelectedBbsReadback
      (retained.outputRegistration (family.registration.atNonce (family.nonce n))).native
      (supplyEnvelope envelope raw).1.envelope raw.1)
    {Bls Tom : Type}
    (source : SourceEphPrepared Bls Tom limbs base.transfer.reps)
    (bls : BlsTransferInterpretation Bls) (tom : TomLinkInterpretation Tom)
    (origin : source.WireOrigin (r := (retained.outputRegistration
      (family.registration.atNonce (family.nonce n))).native) wire bls tom)
    (observed : let v := family.decoratedWireVerifier envelope positions n
      let obs := fixedObservation (profile := profile) base.pedersen v table shake
        (family.decoratedWireParsed envelope positions n) raw
      source.PublicOrigin (r := (retained.outputRegistration
        (family.registration.atNonce (family.nonce n))).native) obs.inner (wireDeviceAnswer (profile := profile) valid obs))
    (checked : source.Checks (r := (retained.outputRegistration (family.registration.atNonce (family.nonce n))).native) bls tom)
    (words : BbsProofWords (L - retained.output.retained.credential.disclosed.length) coreCount)
    (parsed : readBbsProofWords L retained.output.retained.credential.disclosed.length coreCount
      retained.output.retained.credential.bbsProof = some words)
    (pairing : family.pairing (words.firstPoints 0) retained.output.retained.retained.2.issuer =
      family.pairing (words.firstPoints 1) family.bp2)
    (challenge : bbsChallengeReplyAt table
      (canonicalCD7.challengePreimage serializeG1 (wireCD7Inputs base.generators base.pedersen
        retained.output.bbs.statement.domain retained.output.retained.credentialMatch.disclosures base.layout.layout.indexes words
        (framePresentationHeader (octets (family.nonceBytes n)) base.scope.context))) = words.nativeProof.c) :
    evalVerifierReads table shake (family.concreteDecoratedWireRead (profile := profile) envelope positions
      valid width pk n raw) = some source.message := by
  let v := family.decoratedWireVerifier envelope positions n
  let obs := fixedObservation (profile := profile) base.pedersen v table shake
    (family.decoratedWireParsed envelope positions n) raw
  let chosen := family.registration.atNonce (family.nonce n)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, readDomain⟩ := readBbsVerifierInput_original retained.output.bbsRead
  have envelopeEq := (retained.original_bytes_and_disclosures).1
  have selectedRead :
      readSelectedCredential base.layout.credentialIndex (supplyEnvelope envelope raw).1.envelope =
        some retained.output.retained.selected := by
    rw [← envelopeEq]
    exact retained.output.retained.selectionRead
  have selected := Option.some.inj (selectedRead.symm.trans wire.selectionRead)
  have domainWire : base.hashToScalar bbsDomainDst
      (bbsDomainPayload wire.selected.credential.issuerPk wire.selected.credential.header base.generators) =
        some retained.output.bbs.statement.domain := by
    rw [← selected]
    exact readDomain
  have admitted := readBbsVerifierInput_admitsGenerators retained.output.bbsRead
  obtain ⟨message, eph⟩ := retained.preparedEPH chosen wire source bls tom origin obs.inner
    (wireDeviceAnswer (profile := profile) valid obs) observed checked retained.output.bbs.statement.domain admitted domainWire
  have bbs := checkBbsVerifierInput_of_observedWireChecks ordered separate retained.output.bbsRead parsed
    readDomain family.pairing family.bp2 pairing table challenge
  exact (family.concreteDecoratedWireRead_of_native (profile := profile) envelope positions valid width pk n raw table shake
    retained builtEnvelope nonce registration issuer bbs eph).trans (congrArg some message)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.AcceptedTranscript.DecoratedBbsEphRead.preparedEPH
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.concreteDecoratedWireRead_of_preparedSource
