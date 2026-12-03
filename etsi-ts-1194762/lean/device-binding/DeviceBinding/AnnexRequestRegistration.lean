-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedBbsEphPort

namespace DeviceBinding.AcceptedTranscript

/-! A.7.1 request framing and the selected-entry checks for the native BBS/EPH
reader. It checks the request projection against independently configured
issuer, schema, commitment layout and transfer settings. A.7.1.6's schema,
attribute and policy validation remains with the Annex request validator. -/

structure AnnexCredentialRequest where
  issuerKey : Octets
  schemaDigest : Octets
  disclosures : List Octets

structure AnnexPluginEntry where
  id : Octets
  credential : Nat
  attributeName : Octets
  params : Octets

structure AnnexPresentationRequest where
  audience : Octets
  nonce : ByteArray
  credentials : List AnnexCredentialRequest
  plugins : List AnnexPluginEntry

private def frameVar (width : Nat) (value : Octets) : Octets :=
  frameUint width value.length ++ value

private def AnnexCredentialRequest.frame (c : AnnexCredentialRequest) : Octets :=
  frameVar 1 c.issuerKey ++ c.schemaDigest ++ frameUint 1 c.disclosures.length ++
    c.disclosures.flatMap (frameVar 1)

private def AnnexPluginEntry.frame (p : AnnexPluginEntry) : Octets :=
  frameVar 1 p.id ++ frameUint 1 p.credential ++ frameVar 1 p.attributeName ++ frameVar 2 p.params

/-- The A.7.1.6 `encode_request_body` serialization. Registration applies
it after checking the field widths. -/
def AnnexPresentationRequest.body (r : AnnexPresentationRequest) : Octets :=
  frameUint 1 r.credentials.length ++ r.credentials.flatMap AnnexCredentialRequest.frame ++
    frameUint 1 r.plugins.length ++ r.plugins.flatMap AnnexPluginEntry.frame

def AnnexPresentationRequest.context (r : AnnexPresentationRequest) : Octets :=
  frameRequestContext r.audience r.body

/-- The width checks for A.7.1.6 and its wire-typed fields. The independent
`nonce` stays outside the context. -/
def AnnexPresentationRequest.checkWidths (r : AnnexPresentationRequest) : Bool :=
  decide (16 ≤ r.nonce.size ∧ r.nonce.size ≤ 64 ∧ r.audience.length ≤ 1024 ∧
    1 ≤ r.credentials.length ∧ r.credentials.length ≤ 8 ∧ r.plugins.length ≤ 16) &&
  (r.credentials.all (fun c => decide (c.issuerKey.length = 96 ∧ c.schemaDigest.length = 32 ∧
    c.disclosures.length ≤ 64) && c.disclosures.all (fun name => decide (name.length ≤ 64))) &&
  r.plugins.all (fun p => decide (1 ≤ p.id.length ∧ p.id.length ≤ 64 ∧
    p.credential < r.credentials.length ∧ p.attributeName.length ≤ 64 ∧ p.params.length ≤ 1024)))

theorem AnnexPresentationRequest.checkWidths_bounds {r : AnnexPresentationRequest}
    (h : r.checkWidths = true) : 16 ≤ r.nonce.size ∧ r.nonce.size ≤ 64 ∧ r.plugins.length ≤ 16 := by
  unfold checkWidths at h
  have hw := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  exact ⟨hw.1, hw.2.1, hw.2.2.2.2.2⟩

variable {limbs coreCount L : Nat}

/-- The trusted verifier supplies the typed layout. A successful registration
selects its exact original request entry and preserves its configuration. -/
structure AnnexRequestRegistration (base : BbsEphRequest limbs coreCount L)
    (request : AnnexPresentationRequest) where
  entry : AnnexPluginEntry
  widths : request.checkWidths = true
  entryAt : request.plugins[base.layout.pluginIndex]? = some entry
  deviceId : entry.id = octets "ecdsa-pop/1".toUTF8
  credential : entry.credential = base.layout.credentialIndex
  attributeMatches : entry.attributeName = octets base.layout.attributeName
  params : entry.params = octets base.layout.params
  context : request.context = base.scope.context
  pluginIds : request.plugins.map (·.id) = base.scope.pluginIds
  disclosureCounts : request.credentials.map (fun c => c.disclosures.length) = base.scope.disclosureCounts
  issuer : (request.credentials[entry.credential]?).map (·.issuerKey) = some base.scope.issuerKey

/-- Validate the request projection and select the enrolled device entry.
The commitment layout, issuer decoded point and transfer settings come from
the independent native configuration `base`. -/
def registerAnnexRequest (base : BbsEphRequest limbs coreCount L) (request : AnnexPresentationRequest) :
    Option (AnnexRequestRegistration base request) :=
  if hw : request.checkWidths = true then
    match hEntry : request.plugins[base.layout.pluginIndex]? with
    | none => none
    | some entry =>
      if h : entry.id = octets "ecdsa-pop/1".toUTF8 ∧ entry.credential = base.layout.credentialIndex ∧
          entry.attributeName = octets base.layout.attributeName ∧ entry.params = octets base.layout.params ∧
          request.context = base.scope.context ∧ request.plugins.map (·.id) = base.scope.pluginIds ∧
          request.credentials.map (fun c => c.disclosures.length) = base.scope.disclosureCounts ∧
          (request.credentials[entry.credential]?).map (·.issuerKey) = some base.scope.issuerKey then
        some ⟨entry, hw, hEntry, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
          h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
      else none
  else none

/-- Native verifier request with the exact current Annex nonce. -/
def AnnexRequestRegistration.native {base : BbsEphRequest limbs coreCount L}
    {request : AnnexPresentationRequest} (_ : AnnexRequestRegistration base request) :
    BbsEphRequest limbs coreCount L :=
  { base with nonce := request.nonce }

/-- Successful registration supplies the exact nonce and selector bounds to
the typed verifier, including the narrower limits of the Annex. -/
theorem AnnexRequestRegistration.native_bounds {base : BbsEphRequest limbs coreCount L}
    {request : AnnexPresentationRequest} (r : AnnexRequestRegistration base request) :
    r.native.nonce = request.nonce ∧ r.native.layout = base.layout ∧
    16 ≤ r.native.nonce.size ∧ r.native.nonce.size ≤ 64 ∧
    r.native.layout.pluginIndex < request.plugins.length ∧ request.plugins.length ≤ 16 := by
  obtain ⟨hMin, hMax, hPlugins⟩ := request.checkWidths_bounds r.widths
  have hIndex : base.layout.pluginIndex < request.plugins.length := by
    have he := r.entryAt
    by_contra hn
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at he
    cases he
  exact ⟨rfl, rfl, hMin, hMax, hIndex, hPlugins⟩

/-- The selected entry and original nonce satisfy the framing limits of the
concrete canonical message codec. -/
theorem AnnexRequestRegistration.native_framing {base : BbsEphRequest limbs coreCount L}
    {request : AnnexPresentationRequest} (r : AnnexRequestRegistration base request) :
    r.native.layout.pluginIndex < 256 ^ 2 ∧ r.native.nonce.size < 256 ^ 4 ∧
    request.plugins[r.native.layout.pluginIndex]? = some r.entry ∧
    r.native.nonce = request.nonce := by
  obtain ⟨hNonce, _, _, hMax, hIndex, hPlugins⟩ := r.native_bounds
  exact ⟨lt_of_lt_of_le (lt_of_lt_of_le hIndex hPlugins) (by decide),
    lt_of_le_of_lt hMax (by decide), r.entryAt, hNonce⟩

/-- Feed the registered request to the original BBS/EPH reader. A failure at
either stage rejects. -/
def readRegisteredBbsEphOutput (base : BbsEphRequest limbs coreCount L) (request : AnnexPresentationRequest)
    (envelope : Octets) (presentation : ByteArray) :
    Option ((r : AnnexRequestRegistration base request) × BbsEphOutput r.native) := do
  let r ← registerAnnexRequest base request
  let output ← readBbsEphOutput r.native envelope presentation
  pure ⟨r, output⟩

end DeviceBinding.AcceptedTranscript
