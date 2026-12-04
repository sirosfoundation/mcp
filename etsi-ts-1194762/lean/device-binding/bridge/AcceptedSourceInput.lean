-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AcceptedFullSourceRows
import AcceptedSourceObserver
import RawPreparedAuthentication
import DeviceBinding.FixedEphSource

namespace DeviceBinding.AcceptedTranscript

open SharedShaReplay SharedShaXmd

variable {limbs coreCount L : Nat}

/-- The exact source message and first-message bytes survive the ordinary
    registered read and its per-output disclosure rebinding. -/
theorem DecoratedBbsEphRead.frame_key {base : BbsEphRequest limbs coreCount L}
    {request : AnnexPresentationRequest} {positions : DisclosurePositions} {raw : DecoratedRawPresentation}
    (registration : AnnexRequestRegistration base request)
    (read : DecoratedBbsEphRead registration.native positions raw)
    (wire : CanonicalSelectedBbsReadback (read.outputRegistration registration).native raw.1.envelope raw.1.presentation)
    (frame : CanonicalSelectedEphFrame wire)
    (domain : BLSScalar)
    (generators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
        (fun point => point != 0 && point != base.generators.P1)) = true ∧
      (base.generators.Q1 :: List.ofFn base.generators.H).Nodup)
    (domainRead : base.hashToScalar bbsDomainDst
      (bbsDomainPayload wire.selected.credential.issuerPk wire.selected.credential.header base.generators) = some domain) :
    (read.outputRegistration registration).native.codec.hashIn
      read.output.retained.retained.2.statement read.output.retained.retained.2.wire.first =
        (frame.message, frame.proof.wire.tail) := by
  let bound := read.outputRegistration registration
  obtain ⟨output, registered, _, _, _, _, _, _, _, _, _, _, _, _, _, _, key, _, _, _⟩ :=
    readRegisteredBbsEphOutput_of_pointFrames bound wire frame domain generators domainRead
  have original : readRegisteredBbsEphOutput _ request raw.1.envelope raw.1.presentation =
      some ⟨bound, show BbsEphOutput bound.native from read.output⟩ := read.registered_bytes registration
  have eq := eq_of_heq (Sigma.mk.inj (Option.some.inj (original.symm.trans registered))).2
  subst output
  exact key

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

/-- Assemble the accepted source target witness from canonical source byte
    origins and the actual public tables. The nonce and request guard are
    obtained from the registered codec and fixed deployment. -/
noncomputable def PreparedSelectedSource.of_fixedSource (envelope : DecoratedEnvelope) (positions : DisclosurePositions)
    (valid : base.transfer.Valid) (pk : family.issuerModel.PK) (n : Nonce)
    (raw : DecoratedWire) (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (message : ByteArray)
    (retained : DecoratedBbsEphRead (family.registration.atNonce (family.nonce n)).native positions
      (supplyEnvelope envelope raw))
    (builtEnvelope : (envelope raw).isSome = true)
    (issuer : (family.fallback n).configuredPublicKey family.bp2 = pk)
    (ordered : ((List.ofFn base.layout.layout.indexes).map Fin.val).Pairwise (· < ·))
    (separate : ∀ i, base.layout.layout.indexes i ∉ base.scope.disclosureIndexes)
    (wire : CanonicalSelectedBbsReadback
      (retained.outputRegistration (family.registration.atNonce (family.nonce n))).native
      (supplyEnvelope envelope raw).1.envelope raw.1)
    {Bls Tom : Type}
    (primitive : EphSourcePrimitiveInterpretation Bls Tom)
    (deployment : EphSourceRegistration primitive profile limbs base.transfer base.layout.params base.pedersen)
    (width : deployment.width = base.layout.deviceAttribute.bits)
    (source : SourceEphPrepared Bls Tom limbs base.transfer.reps)
    (origin : source.SourceWireOrigin
      (r := (retained.outputRegistration (family.registration.atNonce (family.nonce n))).native) wire primitive deployment)
    (schemaWidth : wire.selected.credential.core.schemaWidth = L)
    (observed : source.PublicOrigin
      (r := (retained.outputRegistration (family.registration.atNonce (family.nonce n))).native)
      (table source.message) (fixedDeviceAnswer table shake profile limbs base.transfer.reps base.transfer.bc
        (valid.challengeMax.trans (by decide)) (source.message, source.proof.frame.wire.tail)))
    (outcomes : (source.comparisons
      (r := (retained.outputRegistration (family.registration.atNonce (family.nonce n))).native)
      primitive.bls primitive.tom).Holds primitive.tom.identity)
    (words : BbsProofWords (L - retained.output.retained.credential.disclosed.length) coreCount)
    (parsed : readBbsProofWords L retained.output.retained.credential.disclosed.length coreCount
      retained.output.retained.credential.bbsProof = some words)
    (pairing : family.pairing (words.firstPoints 0) retained.output.retained.retained.2.issuer =
      family.pairing (words.firstPoints 1) family.bp2)
    (challenge : bbsChallengeReplyAt table
      (canonicalCD7.challengePreimage serializeG1 (wireCD7Inputs base.generators base.pedersen
        retained.output.bbs.statement.domain retained.output.retained.credentialMatch.disclosures base.layout.layout.indexes words
        (framePresentationHeader (octets (family.nonceBytes n)) base.scope.context))) = words.nativeProof.c)
    (target : source.message = message) :
    family.PreparedSelectedSource (profile := profile) envelope positions valid base.layout.deviceAttribute.bits pk n raw
      table shake message Bls Tom := by
  let v := family.decoratedWireVerifier envelope positions n
  let obs := fixedObservation (profile := profile) base.pedersen v table shake
    (family.decoratedWireParsed envelope positions n) raw
  let chosen := family.registration.atNonce (family.nonce n)
  have readDomain : base.hashToScalar bbsDomainDst
      (bbsDomainPayload retained.output.retained.selected.credential.issuerPk
        retained.output.retained.selected.credential.header base.generators) = some retained.output.bbs.statement.domain := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, domain⟩ := readBbsVerifierInput_original retained.output.bbsRead
    exact domain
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
  let nativeOrigin := origin.native schemaWidth
  have frame := retained.frame_key chosen wire nativeOrigin.frame retained.output.bbs.statement.domain admitted domainWire
  have observation := family.decoratedWireObservation_device (profile := profile) envelope positions valid n raw table shake
    retained (source.message, source.proof.frame.wire.tail) frame
  have sameWorld : source.PublicOrigin (r := (retained.outputRegistration chosen).native)
      obs.inner (wireDeviceAnswer (profile := profile) valid obs) := by
    have inner : obs.inner = table source.message := observation.1
    have answer : wireDeviceAnswer (profile := profile) valid obs =
        fixedDeviceAnswer table shake profile limbs base.transfer.reps base.transfer.bc
          (valid.challengeMax.trans (by decide)) (source.message, source.proof.frame.wire.tail) := observation.2
    exact Eq.mp (congrArg₂ (fun digest response =>
      source.PublicOrigin (r := (retained.outputRegistration chosen).native) digest response) inner.symm answer.symm) observed
  have checked := AcceptedSourceEphInput.of_recorded_rows origin schemaWidth sameWorld outcomes
  have reg : DeviceRegistrationMatches base.layout.deviceAttribute.bits limbs base.layout.params profile base.transfer :=
    width ▸ deployment.request
  exact ⟨retained, builtEnvelope, family.decoratedWire_nonce envelope positions n raw retained, reg,
    (family.decoratedWire_issuer envelope positions n raw).trans issuer, ordered, separate, wire, source,
    primitive.bls, primitive.tom, checked.origin, checked.observed, checked.checks,
    words, parsed, pairing, challenge, target⟩

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.AcceptedTranscript.DecoratedBbsEphRead.frame_key
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.PreparedSelectedSource.of_fixedSource
