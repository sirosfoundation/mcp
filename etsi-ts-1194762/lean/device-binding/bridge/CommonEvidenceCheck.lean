-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import CommonEvidenceGuards

/-! Inspect a single tagged record and untrusted EPH hints. All projections
and checks refer to the same selection, registry, table and exact target.
This is a mathematical checker using the registered primitive semantics. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

open AcceptedTranscript SharedShaXmd Socket
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

namespace CommonEvidence
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable {limbs count L : Nat} {profile : Profile} {Nonce K : Type}
variable {base : BbsEphRequest limbs count L} {template : AnnexPresentationRequest}
variable {family : ConfiguredRawFamily base template Nonce K GT}
variable {configs : List FullEnvelopeCredentialConfig} {issuer : BlsG2}
variable {binding : family.OriginalSourceBinding (profile := profile) configs
  (primitives base family.pairing family.bp2 issuer)}
variable {pk : family.issuerModel.PK} {n : Nonce} {raw : DecoratedWire}
variable {table : ByteArray → BindingDigest} {shake : ByteArray → Prefix128}


variable {bls : Value → Option BlsG1} {message : ByteArray}

structure Input where
  record : Value
  lists : EphFieldExportLists BlsG1 TomSource.Point

/-- Absence, invalid encodings, mismatched source fields and failed
primitive checks all reject. No acceptance bit is supplied by the hints. -/
noncomputable def inspect (bls : Value → Option BlsG1)
    (binding : family.OriginalSourceBinding (profile := profile) configs
      (primitives base family.pairing family.bp2 issuer))
    (pk : family.issuerModel.PK) (n : Nonce) (raw : DecoratedWire)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (message : ByteArray) (selection : family.OriginalSourceSelection configs n raw)
    (input : Input) : Option (Checked bls binding pk n raw table shake message) :=
  match decoded : read bls L selection.credential.disclosed.length count limbs base.transfer.reps input.record with
  | none => none
  | some ev =>
    match indexed : input.lists.read limbs base.transfer with
    | none => none
    | some fields =>
      match physical : readPhysicalSelectedEph (selection.wire binding.scope) with
      | none => none
      | some actual =>
        if requestOk :
            (ev.target = message) ∧
            (decide (ev.presentation = raw.1 ∧ ev.nonce = family.nonceBytes n ∧
              ev.context = base.scope.context ∧ ev.envelope = selection.rows.envelope ∧
              ev.credential = base.layout.credentialIndex ∧ ev.plugin = base.layout.pluginIndex) = true) ∧
            (decide (ev.wire = (selection.wire binding.scope).plugin.proof ∧
              ev.params = octets base.layout.params ∧ ev.inner = fields.val.innerSha ∧
              ev.root = fields.val.root ∧ ev.target = fields.val.message) = true) ∧
            (pk.wire = base.scope.issuerKey) ∧
            (decide (ev.bbs.issuerWire = base.scope.issuerKey ∧ ev.bbs.issuer = issuer ∧
              ev.bbs.header = frameCredentialHeader L base.scope.issuerSchema ∧
              ev.bbs.presentationHeader = framePresentationHeader (octets (family.nonceBytes n)) base.scope.context) = true) ∧
            (decide (ev.bbs.committedIndexes = List.ofFn base.layout.layout.indexes ∧
              ev.bbs.signedIndexes = List.ofFn base.layout.layout.limbsSignedIndex ∧
              ev.bbs.disclosures = base.scope.disclosureIndexes.zip selection.values) = true) ∧
            (decide (ev.bbs.generators.P1 = base.generators.P1 ∧ ev.bbs.generators.Q1 = base.generators.Q1 ∧
              List.ofFn ev.bbs.generators.H = List.ofFn base.generators.H ∧ ev.bbs.pedersen.Y0 = base.pedersen.Y0 ∧
              ev.bbs.pedersen.Y1 = base.pedersen.Y1) = true) then
          if bbsOk :
              (ev.bbs.proofWire = selection.credential.bbsProof) ∧
              (selection.values.all (fun x => decide (x < blsOrder)) = true) ∧
              (ev.bbs.domainAgrees table = true) ∧
              (ev.bbs.domain = (primitives base family.pairing family.bp2 issuer).suite.sourceDomain table
                issuer (frameCredentialHeader L base.scope.issuerSchema)) ∧
              (family.pairing ev.bbs.proof.columns.abar issuer +
                family.pairing ev.bbs.proof.columns.bbar (-family.bp2) = 0) ∧
              (RegisteredCurveSuite.arithmetic.challengePreimage serializeG1
                ((ev.bbs.proof.columns.rows base.generators base.pedersen ev.bbs.domain
                  (base.scope.disclosureIndexes.zip selection.values) base.layout.layout.indexes
                  (framePresentationHeader (octets (family.nonceBytes n)) base.scope.context)).inputs 0) = ev.bbs.challengeAddress) ∧
              (sourceFixedExpand (fun k => table (bytes k)) ev.bbs.challengeAddress bbsChallengeDst % blsOrder =
                ev.bbs.challenge) then
            if ephOk :
                (let f := bindCredentialPoints fields.val base.layout.layout ev.bbs.proof.columns binding.device.generators;
                  f.checkPhysicalFields (r := selection.rebound.native) RegisteredCurveSuite.eph fields.property.1 binding.device actual = true) ∧
                (let f := bindCredentialPoints fields.val base.layout.layout ev.bbs.proof.columns binding.device.generators;
                  f.checkPublic (r := selection.rebound.native) RegisteredCurveSuite.eph fields.property.1 profile table shake = true) ∧
                (ev.comparisons.checkRecorded (r := selection.rebound.native) RegisteredCurveSuite.eph.tom.identity = true) ∧
                (let f := bindCredentialPoints fields.val base.layout.layout ev.bbs.proof.columns binding.device.generators;
                  ev.comparisons.checkRegisteredOperands (r := selection.rebound.native)
                    (f.prepared RegisteredCurveSuite.eph fields.property.1) = true) then
              some ⟨selection, input.record, ev, decoded, input.lists, fields, indexed,
                requestOk.1, requestOk.2.1, requestOk.2.2.1, requestOk.2.2.2.1,
                requestOk.2.2.2.2.1, requestOk.2.2.2.2.2.1, requestOk.2.2.2.2.2.2, bbsOk.1,
                bbsOk.2.1, bbsOk.2.2.1, bbsOk.2.2.2.1, bbsOk.2.2.2.2.1, bbsOk.2.2.2.2.2.1, bbsOk.2.2.2.2.2.2,
                actual, physical, ephOk.1, ephOk.2.1, ephOk.2.2.1, ephOk.2.2.2⟩
            else none
          else none
        else none

end CommonEvidence
end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves
