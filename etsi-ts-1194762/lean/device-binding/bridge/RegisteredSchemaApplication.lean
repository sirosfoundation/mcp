-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import RegisteredSchemaRouter
import DeviceBinding.RegisteredSchemaRequest

namespace DeviceBinding.SharedShaReplay

open AcceptedTranscript SharedShaXmd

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
