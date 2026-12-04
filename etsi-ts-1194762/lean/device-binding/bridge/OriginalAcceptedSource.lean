-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalSourceProjection

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript

set_option maxRecDepth 10000
set_option maxHeartbeats 2300000

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce K Bls Tom E2 SourceGT PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]

/-- Fixed source primitive and issuer interpretations for all raw
    presentations and public table draws. -/
structure OriginalSourceInterpretation (Bls Tom E2 SourceGT PairingTarget : Type) (L : Nat)
    [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] where
  suite : FixedSourceBbsSuite Bls E2 SourceGT PairingTarget L
  decoder : CD5SourceCodecInterpretation suite.arithmetic
  issuer : E2
  eph : EphSourcePrimitiveInterpretation Bls Tom
  limbModel : eph.bls.point = suite.arithmetic.point

variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)
variable (configs : List FullEnvelopeCredentialConfig)
variable (fixed : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L)

/-- Bind the fixed interpretations to the independently registered
    issuer, generators, request and credential layout. -/
structure OriginalSourceBinding where
  scope : FullEnvelopeRegisteredScope base configs
  bbs : fixed.suite.Registered base fixed.issuer
  pairing : fixed.suite.pairing.pair = family.pairing
  bp2 : fixed.suite.bp2 = family.bp2
  generators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
    (fun point => point != 0 && point != base.generators.P1)) = true ∧
    (base.generators.Q1 :: List.ofFn base.generators.H).Nodup
  device : EphSourceRegistration fixed.eph profile limbs base.transfer base.layout.params base.pedersen
  width : device.width = base.layout.deviceAttribute.bits

variable {family configs fixed}

/-- Projections of the original accepted ACL2 read under the fixed
    source interpretation. The record contains original parser and
    comparison results, and carries no native verifier verdict. -/
structure OriginalAcceptedSource (binding : family.OriginalSourceBinding (profile := profile) configs fixed)
    (pk : family.issuerModel.PK) (n : Nonce) (raw : DecoratedWire)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (message : ByteArray) where
  selection : family.OriginalSourceSelection configs n raw
  issuerWire : pk.wire = base.scope.issuerKey
  bbs : AcceptedBbsSourceProjection fixed.suite.arithmetic fixed.suite.e1Octets fixed.decoder fixed.suite.pairing
    fixed.issuer table selection.credential L coreCount
  signatureGenerators : bbs.rows.generators = fixed.suite.signatureGenerators
  commitmentGenerators : bbs.rows.pedersen = fixed.suite.commitmentGenerators
  domain : bbs.rows.domain = fixed.suite.sourceDomain table fixed.issuer
    (frameCredentialHeader L base.scope.issuerSchema)
  disclosures : bbs.rows.nativeDisclosed = base.scope.disclosureIndexes.zip (selection.values.map fun x : Nat => (x : BLSScalar))
  indexes : bbs.rows.indexes = base.layout.layout.indexes
  header : bbs.rows.header = framePresentationHeader (octets (family.nonceBytes n)) base.scope.context
  eph : SourceEphPrepared Bls Tom limbs base.transfer.reps
  frames : OriginalEphSourceFrames (r := selection.rebound.native) eph (selection.wire binding.scope)
    fixed.eph binding.device
  limbView : ∀ j, (List.ofFn bbs.rows.words.commitments)[
      ((List.ofFn base.layout.layout.indexes).map Fin.val).idxOf (base.layout.layout.limbsSignedIndex j).val]? =
        some (eph.points.blsCommitment j)
  publicWords : OriginalEphPublicWords (r := selection.rebound.native) eph profile table shake
  outcomes : (eph.comparisons (r := selection.rebound.native) fixed.eph.bls fixed.eph.tom).Holds fixed.eph.tom.identity
  target : eph.message = message

/-- Derive the exact witness for the raw numeric theorem from the
    original accepted source projections on the actual provisioned
    world. All native reader and observer identities follow. -/
theorem OriginalAcceptedSource.prepared
    {binding : family.OriginalSourceBinding (profile := profile) configs fixed}
    {pk : family.issuerModel.PK} {n : Nonce} {raw : DecoratedWire}
    {table : ByteArray → BindingDigest} {shake : ByteArray → Prefix128} {message : ByteArray}
    (source : OriginalAcceptedSource binding pk n raw table shake message)
    (valid : base.transfer.Valid) (domain : Nat)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (domain : BLSScalar))
    (setupWord : domain = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag))) :
    Nonempty (family.PreparedSelectedSource (profile := profile) (originalSourceEnvelope base configs)
      (configs.map (·.disclosedIndexes)) valid base.layout.deviceAttribute.bits pk n raw table shake message Bls Tom) := by
  let sel := source.selection
  let wire := sel.wire binding.scope
  obtain ⟨_, credentialEq, scalarEq, scopeValid⟩ := sel.wire_fields binding.scope
  have ordered := ((sourceScopeForNonce binding.scope family n).indexShape scopeValid).1
  have limbsMatch := source.bbs.limb_points wire credentialEq ordered source.eph.points.blsCommitment source.limbView
  have originalLimbs (j : Fin limbs) : fixed.eph.bls.point (source.eph.points.blsCommitment j) =
      wire.words.commitments (base.layout.layout.position j) :=
    (congrFun fixed.limbModel _).trans (limbsMatch j)
  have ephOrigin := source.frames.origin originalLimbs
  have issuer := configuredIssuer_of_sourceWire family n pk source.issuerWire
  have issuerPoint := binding.bbs.issuer_eq fixed.suite (family.fallback n).configuredIssuerRead
  obtain ⟨generatorRows, pedersenRows⟩ := binding.bbs.generatorRows_eq fixed.suite source.bbs.rows
    source.signatureGenerators source.commitmentGenerators
  have exactWord : fixed.suite.sourceDomain table fixed.issuer (frameCredentialHeader L base.scope.issuerSchema) = domain :=
    (binding.bbs.sourceDomain_eq fixed.suite _ rfl table).trans setupWord.symm
  have range : domain < blsOrder := by
    rw [setupWord]
    exact Nat.mod_lt _ (by decide)
  have reduced : (domain : BLSScalar).val = domain := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt range]
  have domainRow := source.domain.trans (exactWord.trans reduced.symm)
  exact PreparedSelectedSource.of_fullSourceFrames family configs valid pk n raw table shake message
    (sourceScopeForNonce binding.scope family n) scopeValid (sel.built binding.scope) issuer sel.valuesAt wire credentialEq
    scalarEq fixed.eph binding.device binding.width source.eph ephOrigin (sel.wire_width binding.scope)
    (source.publicWords.origin valid) source.outcomes source.target (domain : BLSScalar) installed binding.generators
    fixed.suite.arithmetic fixed.suite.e1Octets fixed.decoder fixed.suite.e1Codec fixed.suite.pairing fixed.suite.sameE1
    binding.pairing fixed.issuer issuerPoint binding.bp2 source.bbs generatorRows pedersenRows domainRow source.disclosures
    source.indexes source.header

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.OriginalAcceptedSource.prepared
