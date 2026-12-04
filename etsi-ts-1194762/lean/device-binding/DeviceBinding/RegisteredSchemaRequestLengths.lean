-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RegisteredSchemaRequest

namespace DeviceBinding.AcceptedTranscript

/-- Replacing the sole schema digest by an equally wide word preserves
    the request body's serialized length. -/
theorem AnnexPresentationRequest.withSingleSchemaDigest_body_length
    (request : AnnexPresentationRequest) (credential : AnnexCredentialRequest)
    (single : request.credentials = [credential]) (digest : Octets)
    (width : digest.length = credential.schemaDigest.length) :
    (request.withSingleSchemaDigest credential digest).body.length = request.body.length := by
  simp only [AnnexPresentationRequest.body, AnnexPresentationRequest.withSingleSchemaDigest, single,
    List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  congr 3
  change ((frameUint 1 credential.issuerKey.length ++ credential.issuerKey) ++ digest ++
    frameUint 1 credential.disclosures.length ++
    credential.disclosures.flatMap (fun name => frameUint 1 name.length ++ name)).length =
    ((frameUint 1 credential.issuerKey.length ++ credential.issuerKey) ++ credential.schemaDigest ++
    frameUint 1 credential.disclosures.length ++
    credential.disclosures.flatMap (fun name => frameUint 1 name.length ++ name)).length
  simp only [List.length_append, width]

/-- Replacing the sole schema digest by an equally wide word preserves
    the length of the framed request context. -/
theorem AnnexPresentationRequest.withSingleSchemaDigest_context_length
    (request : AnnexPresentationRequest) (credential : AnnexCredentialRequest)
    (single : request.credentials = [credential]) (digest : Octets)
    (width : digest.length = credential.schemaDigest.length) :
    (request.withSingleSchemaDigest credential digest).context.length = request.context.length := by
  let named := request.withSingleSchemaDigest credential digest
  have body : named.body.length = request.body.length :=
    request.withSingleSchemaDigest_body_length credential single digest width
  change (frameRequestContext request.audience named.body).length =
    (frameRequestContext request.audience request.body).length
  simp only [frameRequestContext, List.length_append]
  congr 1
  change ((frameUint 1 (octets "body".toUTF8).length ++ octets "body".toUTF8) ++
    (frameUint 4 named.body.length ++ named.body)).length =
    ((frameUint 1 (octets "body".toUTF8).length ++ octets "body".toUTF8) ++
    (frameUint 4 request.body.length ++ request.body)).length
  simp only [List.length_append, body]

/-- Both original registration and its native re-registration expose the
    same context length when the new reply is a 32-octet digest. -/
theorem AnnexRequestRegistration.withSingleSchemaDigest_lengths {limbs n L : Nat}
    {base : BbsEphRequest limbs n L} {request : AnnexPresentationRequest}
    (registration : AnnexRequestRegistration base request) (credential : AnnexCredentialRequest)
    (single : request.credentials = [credential]) (digest : Octets) (width : digest.length = 32) :
    let named := request.withSingleSchemaDigest credential digest
    let registered := registration.withSingleSchemaDigest credential single digest width
    named.body.length = request.body.length ∧ named.context.length = request.context.length ∧
      registered.native.scope.context.length = registration.native.scope.context.length := by
  have checked := registration.widths
  unfold AnnexPresentationRequest.checkWidths at checked
  simp only [single, List.length_cons, List.length_nil, List.all_cons, List.all_nil, Bool.and_true] at checked
  have fields := (Bool.and_eq_true_iff.mp checked).2
  have initial : credential.schemaDigest.length = 32 :=
    (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fields).1).1).2.1
  have same := width.trans initial.symm
  have body := request.withSingleSchemaDigest_body_length credential single digest same
  have context := request.withSingleSchemaDigest_context_length credential single digest same
  refine ⟨body, context, ?_⟩
  change (request.withSingleSchemaDigest credential digest).context.length = base.scope.context.length
  rw [← registration.context]
  exact context

end DeviceBinding.AcceptedTranscript
