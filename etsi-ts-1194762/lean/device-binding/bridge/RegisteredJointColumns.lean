-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import RegisteredBbsSourceColumns
import OriginalEphExport
import DeviceBinding.RegisteredLimbRead

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

open AcceptedTranscript SharedShaXmd Socket
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable {limbs count L : Nat} {profile : Profile} {Nonce K : Type}
variable {base : BbsEphRequest limbs count L} {template : AnnexPresentationRequest}
variable {family : ConfiguredRawFamily base template Nonce K GT}
variable {configs : List FullEnvelopeCredentialConfig} {issuer : BlsG2}
variable {binding : family.OriginalSourceBinding (profile := profile) configs
  (primitives base family.pairing family.bp2 issuer)}
variable {pk : family.issuerModel.PK} {n : Nonce} {raw : DecoratedWire}
variable {table : ByteArray → BindingDigest} {shake : ByteArray → Prefix128}

private theorem map_disclosures {A : Type} (ix : List A) (xs : List Nat) :
    (ix.zip xs).map (fun p => (p.1, (p.2 : BLSScalar))) = ix.zip (xs.map (fun x : Nat => (x : BLSScalar))) := by
  induction ix generalizing xs with
  | nil => simp
  | cons i ix ih =>
    cases xs with
    | nil => simp
    | cons x xs => simp only [List.zip_cons_cons, List.map_cons, ih]

/-- Supply the BLS operands used by the device directly from the decoded
credential's commitment column and the generator pair installed for that
credential. The other point and response rows come from the EPH proof. -/
def bindCredentialPoints {u reps : Nat}
    (fields : EphFieldExport BlsG1 TomSource.Point limbs reps)
    (layout : RequestLayout limbs count L) (columns : BbsSourceColumns u count)
    (generators : BlsG1 × BlsG1) : EphFieldExport BlsG1 TomSource.Point limbs reps :=
  {fields with points := fields.points.fromRegisteredCredential layout columns.words.commitments generators}

/-- Construct the joint source record for one original presentation. The
caller supplies the decoded CD5 columns and their original checks, and
the EPH frames, public words and comparison outcomes at those same
credential commitments. No additional cross-slot equality, BBS verifier
verdict or full-verifier verdict is a premise. -/
noncomputable def originalJointColumns
    (selection : family.OriginalSourceSelection configs n raw)
    (key : pk.wire = base.scope.issuerKey)
    (columns : BbsSourceColumns (L - selection.credential.disclosed.length) count)
    (fields : EphFieldExport BlsG1 TomSource.Point limbs base.transfer.reps)
    (bounded : fields.responses.Bounded base.transfer)
    (address : Octets)
    (original : columns.frame = selection.credential.bbsProof)
    (first : ∀ p ∈ columns.first, p ≠ 0)
    (commitments : ∀ p ∈ columns.commitments, p ≠ 0)
    (responses : ∀ x ∈ columns.responses, 0 < x ∧ x < blsOrder)
    (openings : ∀ x ∈ columns.openingsAndChallenge, 0 < x ∧ x < blsOrder)
    (mapped : ∀ x ∈ selection.values, x < blsOrder)
    (pairingOk : family.pairing columns.abar issuer + family.pairing columns.bbar (-family.bp2) = 0)
    (preimage : let fixed := primitives base family.pairing family.bp2 issuer
      let domain := fixed.suite.sourceDomain table issuer (frameCredentialHeader L base.scope.issuerSchema)
      RegisteredCurveSuite.arithmetic.challengePreimage serializeG1
        ((columns.rows base.generators base.pedersen domain (base.scope.disclosureIndexes.zip selection.values)
          base.layout.layout.indexes (framePresentationHeader (octets (family.nonceBytes n)) base.scope.context)).inputs 0) = address)
    (challenge : sourceFixedExpand (fun k => table (bytes k)) address bbsChallengeDst % blsOrder = columns.challenge)
    (deviceRows :
      let boundFields := bindCredentialPoints fields base.layout.layout columns binding.device.generators
      let eph := boundFields.prepared RegisteredCurveSuite.eph bounded
      OriginalEphSourceFrames (r := selection.rebound.native) eph (selection.wire binding.scope)
        RegisteredCurveSuite.eph binding.device ∧
      OriginalEphPublicWords (r := selection.rebound.native) eph profile table shake ∧
      (eph.comparisons (r := selection.rebound.native) RegisteredCurveSuite.eph.bls RegisteredCurveSuite.eph.tom).Holds
        RegisteredCurveSuite.eph.tom.identity) :
    OriginalAcceptedSource binding pk n raw table shake fields.message := by
  let fixed := primitives base family.pairing family.bp2 issuer
  let domain := fixed.suite.sourceDomain table issuer (frameCredentialHeader L base.scope.issuerSchema)
  let disclosed := base.scope.disclosureIndexes.zip selection.values
  have values : ∀ p ∈ disclosed, p.2 < blsOrder :=
    fun p hp => mapped p.2 (List.of_mem_zip hp).2
  let bbs := acceptedBbsProjection base family.pairing family.bp2 issuer table selection.credential columns
    base.generators base.pedersen domain disclosed base.layout.layout.indexes
    (framePresentationHeader (octets (family.nonceBytes n)) base.scope.context) address
    original first commitments responses openings values pairingOk preimage challenge
  let boundFields := bindCredentialPoints fields base.layout.layout columns binding.device.generators
  let eph := boundFields.prepared RegisteredCurveSuite.eph bounded
  have ordered := ((sourceScopeForNonce binding.scope family n).indexShape (selection.wire_fields binding.scope).2.2.2).1
  refine ⟨selection, key, bbs, rfl, rfl, rfl, ?_, rfl, rfl, eph, deviceRows.1, ?_,
    deviceRows.2.1, deviceRows.2.2, rfl⟩
  · exact map_disclosures base.scope.disclosureIndexes selection.values
  · exact fun j => fields.points.fromRegisteredCredential_limbView base.layout.layout columns.words
      binding.device.generators ordered j

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves.originalJointColumns
