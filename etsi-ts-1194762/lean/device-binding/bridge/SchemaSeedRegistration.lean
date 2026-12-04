-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalRawSourceAuthentication
import RegisteredSchemaApplication
import DeviceBinding.RegisteredParserContext
import DeviceBinding.RegisteredSchemaRequestLengths

namespace DeviceBinding.SharedShaReplay

open AcceptedTranscript SharedShaXmd

variable {limbs coreCount L : Nat}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}

/-- The request template and its single registered schema are fixed before
    the public oracle is sampled. -/
structure SchemaRegistrationInput (base : BbsEphRequest limbs coreCount L)
    (template : AnnexPresentationRequest) where
  initial : AnnexRequestRegistration base template
  credential : AnnexCredentialRequest
  single : template.credentials = [credential]
  schemaTail : base.scope.issuerSchema.getLast? = some 0

/-- Name the request with its saved public SHA reply before issuance and
    renewal of the original request nonce. -/
structure SchemaSeedRegistration (base : BbsEphRequest limbs coreCount L)
    (template : AnnexPresentationRequest) extends SchemaRegistrationInput base template where
  digest : BindingDigest

namespace SchemaRegistrationInput

def address (_setup : SchemaRegistrationInput base template) : ByteArray :=
  registeredSchemaAddress base.scope.issuerSchema

def withDigest (setup : SchemaRegistrationInput base template) (digest : BindingDigest) :
    SchemaSeedRegistration base template :=
  ⟨setup, digest⟩

end SchemaRegistrationInput

namespace SchemaSeedRegistration

variable (s : SchemaSeedRegistration base template)

def address : ByteArray := s.toSchemaRegistrationInput.address

def cache : Cache :=
  Function.update (fun _ => none) s.address (some s.digest)

def request : AnnexPresentationRequest :=
  template.withSingleSchemaDigest s.credential (schemaReplyBytes (fun _ => s.digest) base.scope.issuerSchema)

def requestBase : BbsEphRequest limbs coreCount L :=
  base.forRequestContext s.request

def registration : AnnexRequestRegistration s.requestBase s.request :=
  schemaRegistrationAt s.initial s.credential s.single (fun _ => s.digest)

/-- The native registration is the original parser applied after naming
    the schema from the captured public reply. -/
theorem read : registerAnnexRequest s.requestBase s.request = some s.registration :=
  registerAnnexRequest_schemaReply s.initial s.credential s.single (fun _ => s.digest)

/-- In every table that retains the seeded cell, the request digest is
    the actual public reply at that original schema address. -/
theorem request_of_table (table : ByteArray → BindingDigest) (hit : table s.address = s.digest) :
    template.withSingleSchemaDigest s.credential (schemaReplyBytes table base.scope.issuerSchema) = s.request := by
  unfold request schemaReplyBytes
  change template.withSingleSchemaDigest s.credential (octets (be 32 (table s.address).val)) =
    template.withSingleSchemaDigest s.credential (octets (be 32 s.digest.val))
  rw [hit]

theorem router_misses (fits : limbs * base.transfer.reps ≤ 65536) :
    AuxiliaryCommon.readRole limbs base.transfer.reps s.address = none ∧
      AuxiliaryXmd.readFirst AuxiliaryCommon.bbsTag s.address = none :=
  registeredSchema_router_misses fits base.scope.issuerSchema s.schemaTail

/-- The selected-entry registration is the same when the issuer's domain
    callback is provisioned. The request layout and framing stay fixed. -/
def registrationAtProvisionedDomain (a : Nat) : AnnexRequestRegistration
    (AuxiliaryCommon.ConfiguredRawFamily.requestWithProvisionedDomain s.requestBase a) s.request := by
  let prior := s.registration
  exact ⟨prior.entry, prior.widths, prior.entryAt, prior.deviceId, prior.credential,
    prior.attributeMatches, prior.params, prior.context, prior.pluginIds, prior.disclosureCounts, prior.issuer⟩

/-- Provisioning the BBS domain reuses the preparatory wire read for this
    schema reply. The original signed proof may fail its challenge under
    the new domain; only the parser's fallback is needed here. -/
theorem parser_at_provisioned_domain (a : Nat) (nonce : AnnexVerifierNonce)
    (registered : AnnexRequestRegistration
      (AuxiliaryCommon.ConfiguredRawFamily.requestWithProvisionedDomain s.requestBase a) s.request)
    (out : BbsEphOutput (s.registration.atNonce nonce).native) :
    ∃ next : BbsEphOutput (registered.atNonce nonce).native, next.envelope = out.envelope ∧
      next.presentation = out.presentation ∧ next.bbs.statement.domain = (a : BLSScalar) :=
  out.withRegisteredDomain (registered.atNonce nonce).native.hashToScalar _
    (AuxiliaryCommon.ConfiguredRawFamily.requestWithProvisionedDomain_hash s.requestBase a)

/-- One successful preparatory read at the initial registration supplies a
    parser witness after naming the schema and provisioning the issuer.
    The envelope is reframed for the new context and the presentation
    bytes are reused. -/
theorem parser_from_initial_at_provisioned_domain (a : Nat) (nonce : AnnexVerifierNonce)
    (registered : AnnexRequestRegistration
      (AuxiliaryCommon.ConfiguredRawFamily.requestWithProvisionedDomain s.requestBase a) s.request)
    (out : BbsEphOutput (s.initial.atNonce nonce).native) :
    ∃ next : BbsEphOutput (registered.atNonce nonce).native,
      next.presentation = out.presentation ∧ next.bbs.statement.domain = (a : BLSScalar) := by
  have lengths := s.initial.withSingleSchemaDigest_lengths s.credential s.single
    (schemaReplyBytes (fun _ => s.digest) base.scope.issuerSchema) (schemaReplyBytes_length _ _)
  have width : s.request.context.length = (s.initial.atNonce nonce).native.scope.context.length :=
    lengths.2.2
  obtain ⟨named, presentation⟩ := out.rebindContext s.request.context width nonce
  let namedRead : BbsEphOutput (s.registration.atNonce nonce).native := named
  obtain ⟨next, _, same, domain⟩ := s.parser_at_provisioned_domain a nonce registered namedRead
  exact ⟨next, same.trans presentation, domain⟩

end SchemaSeedRegistration

/-- A single initial parser witness supplies the concrete registrations
    and preparatory reads for all schema replies and BBS domain results. -/
theorem SchemaRegistrationInput.parserSeeds (setup : SchemaRegistrationInput base template)
    (nonce : AnnexVerifierNonce) (out : BbsEphOutput (setup.initial.atNonce nonce).native)
    (digest : BindingDigest) (a : Nat) :
    let s := setup.withDigest digest
    ∃ next : BbsEphOutput ((s.registrationAtProvisionedDomain a).atNonce nonce).native,
      next.presentation = out.presentation ∧ next.bbs.statement.domain = (a : BLSScalar) :=
  (setup.withDigest digest).parser_from_initial_at_provisioned_domain a nonce
    ((setup.withDigest digest).registrationAtProvisionedDomain a) out

end DeviceBinding.SharedShaReplay
