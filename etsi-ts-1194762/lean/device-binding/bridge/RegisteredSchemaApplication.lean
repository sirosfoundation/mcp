-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import RegisteredSchemaRouter
import DeviceBinding.RegisteredSchemaRequest

namespace DeviceBinding.SharedShaReplay

open AcceptedTranscript SharedShaXmd

/-- Name the selected issuer schema by the response on the actual public SHA
    table. The octets are big-endian, as in the direct SHA interface. -/
def schemaReplyBytes (sha : ByteArray → BindingDigest) (schema : Octets) : Octets :=
  octets (be 32 (sha (registeredSchemaAddress schema)).val)

theorem schemaReplyBytes_length (sha : ByteArray → BindingDigest) (schema : Octets) :
    (schemaReplyBytes sha schema).length = 32 := by
  change (be 32 (sha (registeredSchemaAddress schema)).val).data.toList.length = 32
  rw [Array.length_toList]
  exact be_size 32 (sha (registeredSchemaAddress schema)).val

variable {limbs n L : Nat} {base : BbsEphRequest limbs n L} {template : AnnexPresentationRequest}

/-- Reading the selected issuer's schema entry on the public table sets the
    digest in the one-credential request and recomputes its registered context.
    A valid template supplies layout and width information independently. -/
def schemaRegistrationAt (registration : AnnexRequestRegistration base template)
    (credential : AnnexCredentialRequest) (single : template.credentials = [credential])
    (sha : ByteArray → BindingDigest) :
    let named := template.withSingleSchemaDigest credential (schemaReplyBytes sha base.scope.issuerSchema)
    AnnexRequestRegistration (base.forRequestContext named) named :=
  registration.withSingleSchemaDigest credential single _ (schemaReplyBytes_length _ _)

theorem registerAnnexRequest_schemaReply (registration : AnnexRequestRegistration base template)
    (credential : AnnexCredentialRequest) (single : template.credentials = [credential])
    (sha : ByteArray → BindingDigest) :
    let named := template.withSingleSchemaDigest credential (schemaReplyBytes sha base.scope.issuerSchema)
    registerAnnexRequest (base.forRequestContext named) named =
      some (schemaRegistrationAt registration credential single sha) :=
  (schemaRegistrationAt registration credential single sha).read

end DeviceBinding.SharedShaReplay
