-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9WireOutput
import DeviceBinding.RegisteredSchemaRequest
import DeviceBinding.SelectedOriginalAuthentication

namespace DeviceBinding.AcceptedTranscript.G9

variable {limbs coreCount L k : Nat}
variable {base : BbsEphRequest limbs coreCount L}
variable {date : DateRangePortConfig coreCount} {pseudonym : PolynomialPseudonymPortConfig coreCount k}
variable {digest : ByteArray → BindingDigest}

/-- A successful four-entry read names the schema by its framed digest in
the original request and retains its full encoding in the credential header
and in the BBS domain computation for the same credential. -/
theorem readRegisteredWireOutput_schema {request : AnnexPresentationRequest} {envelope : Octets}
    {presentation : ByteArray} {o : RegisteredWireOutput base date pseudonym digest}
    (read : readRegisteredWireOutput base date pseudonym digest request envelope presentation = some o) :
    (request.credentials.head?).map (·.schemaDigest) =
      some (SharedShaReplay.schemaReplyBytes digest base.scope.issuerSchema) ∧
    o.output.retained.selected.credential.header = frameCredentialHeader L base.scope.issuerSchema ∧
    base.hashToScalar bbsDomainDst
      (bbsDomainPayload base.scope.issuerKey (frameCredentialHeader L base.scope.issuerSchema) base.generators) =
        some o.output.bbs.statement.domain := by
  have original := (readRegisteredWireOutput_inputs base date pseudonym digest read).1
  have named := o.schema
  rw [original] at named
  exact ⟨named, o.output.retained.credentialMatch.header, o.output.configuredDomainReply⟩

/-- A request with the wrong digest cannot yield an output, regardless of
the supplied presentation or the plugin replies. -/
theorem readRegisteredWireOutput_wrongDigest (request : AnnexPresentationRequest)
    (envelope : Octets) (presentation : ByteArray)
    (mismatch : ¬ NamesSchema request base.scope.issuerSchema digest) :
    readRegisteredWireOutput base date pseudonym digest request envelope presentation = none := by
  unfold readRegisteredWireOutput
  split
  · next valid => exact (mismatch valid.2.2).elim
  · rfl

private theorem singleDigest (request : AnnexPresentationRequest)
    (credential : AnnexCredentialRequest) (name : Octets) :
    ((request.withSingleSchemaDigest credential name).credentials.head?).map (·.schemaDigest) =
      some name := rfl

/-- The naming check admits schemas longer than a digest. This needs no
successful presentation as a premise. Substituting the digest for the
schema in the credential header would give different bytes. -/
theorem namesSchema_long (request : AnnexPresentationRequest) (credential : AnnexCredentialRequest)
    (width : Nat) (encoded : Octets) (hash : ByteArray → BindingDigest)
    (long : 32 < encoded.length) :
    let name := SharedShaReplay.schemaReplyBytes hash encoded
    NamesSchema (request.withSingleSchemaDigest credential name) encoded hash ∧
      name.length = 32 ∧ frameCredentialHeader width encoded ≠ frameCredentialHeader width name := by
  intro name
  have hw : name.length = 32 := SharedShaReplay.schemaReplyBytes_length hash encoded
  refine ⟨?_, hw, ?_⟩
  · exact singleDigest request credential name
  · intro eq
    have h := congrArg List.length eq
    rw [frameCredentialHeader_length, frameCredentialHeader_length, hw] at h
    omega

end DeviceBinding.AcceptedTranscript.G9
