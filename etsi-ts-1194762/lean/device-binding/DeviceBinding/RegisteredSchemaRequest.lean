-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnnexRequestRegistration

namespace DeviceBinding.AcceptedTranscript

/-- Fill the digest field of a single-credential request, retaining the
    issuer, disclosures, nonce and plugin entries. -/
def AnnexPresentationRequest.withSingleSchemaDigest (request : AnnexPresentationRequest)
    (credential : AnnexCredentialRequest) (digest : Octets) : AnnexPresentationRequest :=
  { request with credentials := [{ credential with schemaDigest := digest }] }

/-- A.7.1.7 binds the new request body in the verifier context. All original
    issuer parameters, including the encoded schema in the signature header,
    are already fixed. -/
def BbsEphRequest.forRequestContext {limbs n L : Nat} (base : BbsEphRequest limbs n L)
    (request : AnnexPresentationRequest) : BbsEphRequest limbs n L :=
  { base with scope := { base.scope with context := request.context } }

variable {limbs n L : Nat} {base : BbsEphRequest limbs n L} {request : AnnexPresentationRequest}

/-- Installing a previously read 32-octet digest preserves structural
    registration with the recomputed context. The caller supplies the reply
    from the registered schema address on its own actual SHA table. -/
def AnnexRequestRegistration.withSingleSchemaDigest
    (reg : AnnexRequestRegistration base request) (credential : AnnexCredentialRequest)
    (single : request.credentials = [credential]) (digest : Octets) (width : digest.length = 32) :
    let named := request.withSingleSchemaDigest credential digest
    AnnexRequestRegistration (base.forRequestContext named) named := by
  let named := request.withSingleSchemaDigest credential digest
  have previous := reg.widths
  unfold AnnexPresentationRequest.checkWidths at previous
  simp only [single, List.length_cons, List.length_nil, List.all_cons, List.all_nil,
    Bool.and_true] at previous
  have oldWidth : credential.schemaDigest.length = 32 := by
    have hc := (Bool.and_eq_true_iff.mp previous).2
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1).2.1
  have atZero : reg.entry.credential = 0 := by
    have hi := reg.issuer
    rw [single] at hi
    cases index : reg.entry.credential with
    | zero => rfl
    | succ k => simp [index] at hi
  refine ⟨reg.entry, ?_, reg.entryAt, reg.deviceId, reg.credential, reg.attributeMatches,
    reg.params, rfl, reg.pluginIds, ?_, ?_⟩
  · simpa [AnnexPresentationRequest.checkWidths, AnnexPresentationRequest.withSingleSchemaDigest,
      width, oldWidth, single, Bool.and_eq_true, decide_eq_true_eq] using previous
  · simpa [AnnexPresentationRequest.withSingleSchemaDigest, BbsEphRequest.forRequestContext,
      single] using reg.disclosureCounts
  · simpa [AnnexPresentationRequest.withSingleSchemaDigest, BbsEphRequest.forRequestContext,
      single, atZero] using reg.issuer

/-- The selected parser actually accepts the reconstructed registration. -/
theorem registerAnnexRequest_singleSchemaDigest
    (reg : AnnexRequestRegistration base request) (credential : AnnexCredentialRequest)
    (single : request.credentials = [credential]) (digest : Octets) (width : digest.length = 32) :
    let named := request.withSingleSchemaDigest credential digest
    registerAnnexRequest (base.forRequestContext named) named =
      some (reg.withSingleSchemaDigest credential single digest width) :=
  (reg.withSingleSchemaDigest credential single digest width).read

/-- The BBS issuer-domain input includes the encoded schema and is independent
    of the naming digest installed in the new presentation context. -/
theorem BbsEphRequest.forRequestContext_domainPayload
    (r : BbsEphRequest limbs n L) (named : AnnexPresentationRequest) :
    let next := r.forRequestContext named
    bbsDomainPayload next.scope.issuerKey (frameCredentialHeader L next.scope.issuerSchema) next.generators =
      bbsDomainPayload r.scope.issuerKey (frameCredentialHeader L r.scope.issuerSchema) r.generators := rfl

end DeviceBinding.AcceptedTranscript
