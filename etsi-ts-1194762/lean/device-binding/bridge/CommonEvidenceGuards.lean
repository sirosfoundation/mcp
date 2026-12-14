-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import CommonEvidence
import RegisteredJointColumns
import OriginalEphPhysical

/-! A checked projection of one exported ACL2 result. The untrusted auxiliary
field lists supply EPH decompositions. They must pass the physical-wire,
public-word and registered-operand checks at the original CD5 commitments.
The caller still relates an actual accepted ACL2 call and its primitive
interpretations to the evidence supplied here. -/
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


variable {message : ByteArray}

abbrev Packed (cfg : TransferConfig) (limbs : Nat) :=
  { fields : EphFieldExport BlsG1 TomSource.Point limbs cfg.reps //
    fields.responses.Bounded cfg ∧ fields.holderNonce.length = 32 }

/-- The caller fixes the registration, hash tables, raw presentation and
target. The evidence provides the original ACL2 alist and auxiliary field
lists. The CD5 and EPH operands are read together. -/
structure Checked (bls : Value → Option BlsG1)
    (binding : family.OriginalSourceBinding (profile := profile) configs
      (primitives base family.pairing family.bp2 issuer))
    (pk : family.issuerModel.PK) (n : Nonce) (raw : DecoratedWire)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (message : ByteArray) where
  selection : family.OriginalSourceSelection configs n raw
  record : Value
  ev : Decoded L selection.credential.disclosed.length count limbs base.transfer.reps
  decoded : read bls L selection.credential.disclosed.length count limbs base.transfer.reps record = some ev
  lists : EphFieldExportLists BlsG1 TomSource.Point
  fields : Packed base.transfer limbs
  indexed : lists.read limbs base.transfer = some fields
  target : ev.target = message
  source : decide (ev.presentation = raw.1 ∧ ev.nonce = family.nonceBytes n ∧
    ev.context = base.scope.context ∧ ev.envelope = selection.rows.envelope ∧
    ev.credential = base.layout.credentialIndex ∧ ev.plugin = base.layout.pluginIndex) = true
  payload : decide (ev.wire = (selection.wire binding.scope).plugin.proof ∧
    ev.params = octets base.layout.params ∧ ev.inner = fields.val.innerSha ∧
    ev.root = fields.val.root ∧ ev.target = fields.val.message) = true
  key : pk.wire = base.scope.issuerKey
  registration : decide (ev.bbs.issuerWire = base.scope.issuerKey ∧ ev.bbs.issuer = issuer ∧
    ev.bbs.header = frameCredentialHeader L base.scope.issuerSchema ∧
    ev.bbs.presentationHeader = framePresentationHeader (octets (family.nonceBytes n)) base.scope.context) = true
  layout : decide (ev.bbs.committedIndexes = List.ofFn base.layout.layout.indexes ∧
    ev.bbs.signedIndexes = List.ofFn base.layout.layout.limbsSignedIndex ∧
    ev.bbs.disclosures = base.scope.disclosureIndexes.zip selection.values) = true
  generators : decide (ev.bbs.generators.P1 = base.generators.P1 ∧ ev.bbs.generators.Q1 = base.generators.Q1 ∧
    List.ofFn ev.bbs.generators.H = List.ofFn base.generators.H ∧ ev.bbs.pedersen.Y0 = base.pedersen.Y0 ∧
    ev.bbs.pedersen.Y1 = base.pedersen.Y1) = true
  original : ev.bbs.proofWire = selection.credential.bbsProof
  mapped : selection.values.all (fun x => decide (x < blsOrder)) = true
  domainCheck : ev.bbs.domainAgrees table = true
  domain : ev.bbs.domain = (primitives base family.pairing family.bp2 issuer).suite.sourceDomain table
    issuer (frameCredentialHeader L base.scope.issuerSchema)
  pairing : family.pairing ev.bbs.proof.columns.abar issuer +
    family.pairing ev.bbs.proof.columns.bbar (-family.bp2) = 0
  preimage : RegisteredCurveSuite.arithmetic.challengePreimage serializeG1
    ((ev.bbs.proof.columns.rows base.generators base.pedersen ev.bbs.domain
      (base.scope.disclosureIndexes.zip selection.values) base.layout.layout.indexes
      (framePresentationHeader (octets (family.nonceBytes n)) base.scope.context)).inputs 0) = ev.bbs.challengeAddress
  challenge : sourceFixedExpand (fun k => table (bytes k)) ev.bbs.challengeAddress bbsChallengeDst % blsOrder =
    ev.bbs.challenge
  actual : PhysicalSelectedEphFields limbs base.transfer.reps
  physical : readPhysicalSelectedEph (selection.wire binding.scope) = some actual
  frameCheck : let f := bindCredentialPoints fields.val base.layout.layout ev.bbs.proof.columns binding.device.generators
    f.checkPhysicalFields (r := selection.rebound.native) RegisteredCurveSuite.eph fields.property.1 binding.device actual = true
  publicCheck : let f := bindCredentialPoints fields.val base.layout.layout ev.bbs.proof.columns binding.device.generators
    f.checkPublic (r := selection.rebound.native) RegisteredCurveSuite.eph fields.property.1 profile table shake = true
  rowsCheck : ev.comparisons.checkRecorded (r := selection.rebound.native) RegisteredCurveSuite.eph.tom.identity = true
  operands : let f := bindCredentialPoints fields.val base.layout.layout ev.bbs.proof.columns binding.device.generators
    ev.comparisons.checkRegisteredOperands (r := selection.rebound.native)
      (f.prepared RegisteredCurveSuite.eph fields.property.1) = true

variable {bls : Value → Option BlsG1}

omit [DecidableEq GT] in
theorem Checked.reads_target (c : Checked bls binding pk n raw table shake message) :
    c.record.readOriginalTarget = some message := by
  rw [read_target c.decoded, c.target]

private theorem unpackDecision (p : Prop) (inst : Decidable p)
    (h : @decide p inst = true) : p := @of_decide_eq_true p inst h

/-- Checked evidence constructs the original record. There is no premise
of native acceptance, a matching extracted witness, or an equality of
independently supplied BBS and EPH commitments. -/
noncomputable def Checked.toSource (c : Checked bls binding pk n raw table shake message) :
    OriginalAcceptedSource binding pk n raw table shake message := by
  have hm : c.fields.val.message = message :=
    (of_decide_eq_true c.payload).2.2.2.2.symm.trans c.target
  rw [← hm]
  refine originalJointColumns c.selection c.key c.ev.bbs.proof.columns c.fields.val c.fields.property.1
    c.ev.bbs.challengeAddress (c.ev.bbs.original.trans c.original) ?_ ?_ ?_ ?_ ?_ c.pairing ?_
    (c.challenge.trans c.ev.bbs.challengeWord) ?_
  · exact fun p hp => bne_iff_ne.mp (List.all_eq_true.mp c.ev.bbs.proof.firstGood p hp)
  · exact fun p hp => bne_iff_ne.mp (List.all_eq_true.mp c.ev.bbs.proof.commitmentsGood p hp)
  · exact fun x hx => of_decide_eq_true (List.all_eq_true.mp c.ev.bbs.proof.responsesGood x hx)
  · exact fun x hx => of_decide_eq_true (List.all_eq_true.mp c.ev.bbs.proof.openingsGood x hx)
  · exact fun x hx => of_decide_eq_true (List.all_eq_true.mp c.mapped x hx)
  · have eq := c.preimage
    rw [c.domain] at eq
    exact eq
  · let f := bindCredentialPoints c.fields.val base.layout.layout c.ev.bbs.proof.columns binding.device.generators
    obtain ⟨wire, msg, nonce, gens⟩ := of_decide_eq_true c.frameCheck
    have result := (c.ev.comparisons.checkRecorded_iff (r := c.selection.rebound.native)
      RegisteredCurveSuite.eph.tom.identity).mp c.rowsCheck
    have operands : c.ev.comparisons = (f.prepared RegisteredCurveSuite.eph c.fields.property.1).comparisons
        (r := c.selection.rebound.native) RegisteredCurveSuite.eph.bls RegisteredCurveSuite.eph.tom := by
      have h := c.operands
      unfold EphSourceComparisons.checkRegisteredOperands at h
      exact unpackDecision _ _ h
    rw [operands] at result
    exact ⟨f.toOriginalFrames_ofPhysical (r := c.selection.rebound.native) RegisteredCurveSuite.eph c.fields.property.1
      (c.selection.wire binding.scope) binding.device c.fields.property.2 c.physical wire msg nonce gens,
      f.toOriginalPublicWords (r := c.selection.rebound.native) RegisteredCurveSuite.eph
        c.fields.property.1 profile table shake c.publicCheck, result⟩

end CommonEvidence
end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves
