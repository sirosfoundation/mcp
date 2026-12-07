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

/-- The selected plugin's transmitted field widths are certified at request registration. -/
theorem AnnexPresentationRequest.pluginWidths {r : AnnexPresentationRequest}
    (h : r.checkWidths = true) {p : AnnexPluginEntry} (hp : p ∈ r.plugins) :
    p.id.length ≤ 64 ∧ p.attributeName.length ≤ 64 ∧ p.params.length ≤ 1024 := by
  unfold checkWidths at h
  have hw := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2 p hp)
  exact ⟨hw.2.1, hw.2.2.2.1, hw.2.2.2.2⟩

/-- The registered request checks bound the complete framed context. -/
theorem AnnexPresentationRequest.context_length_le {r : AnnexPresentationRequest}
    (h : r.checkWidths = true) : r.context.length ≤ 2 ^ 20 := by
  have width := h
  unfold checkWidths at width
  obtain ⟨head, entries⟩ := Bool.and_eq_true_iff.mp width
  obtain ⟨credentialWidths, _⟩ := Bool.and_eq_true_iff.mp entries
  have head := of_decide_eq_true head
  have hCredential (c : AnnexCredentialRequest) (hc : c ∈ r.credentials) : c.frame.length ≤ 4290 := by
    obtain ⟨header, names⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp credentialWidths c hc)
    obtain ⟨issuer, schema, count⟩ := of_decide_eq_true header
    have bound := flatMap_boundedLength (frameVar 1) c.disclosures 65 fun w hw => by
      have hw := of_decide_eq_true (List.all_eq_true.mp names w hw)
      simp only [frameVar, List.length_append, frameUint_length]
      omega
    simp only [AnnexCredentialRequest.frame, frameVar, List.length_append, frameUint_length, issuer, schema]
    omega
  have hPlugin (p : AnnexPluginEntry) (hp : p ∈ r.plugins) : p.frame.length ≤ 1157 := by
    obtain ⟨id, name, params⟩ := r.pluginWidths h hp
    simp only [AnnexPluginEntry.frame, frameVar, List.length_append, frameUint_length]
    omega
  have credentials := flatMap_boundedLength AnnexCredentialRequest.frame r.credentials 4290 hCredential
  have plugins := flatMap_boundedLength AnnexPluginEntry.frame r.plugins 1157 hPlugin
  simp only [AnnexPresentationRequest.context, frameRequestContext_length, AnnexPresentationRequest.body,
    List.length_append, frameUint_length]
  omega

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

/-- The selected-entry facts are sufficient for the actual registration. -/
theorem AnnexRequestRegistration.read {base : BbsEphRequest limbs coreCount L}
    {request : AnnexPresentationRequest} (registration : AnnexRequestRegistration base request) :
    registerAnnexRequest base request = some registration := by
  unfold registerAnnexRequest
  split
  next hWidth =>
    split
    next hNone => rw [registration.entryAt] at hNone; cases hNone
    next entry hSome =>
      have hEntry := Option.some.inj (hSome.symm.trans registration.entryAt)
      subst entry
      split
      next h => cases registration; rfl
      next h =>
        exact (h ⟨registration.deviceId, registration.credential, registration.attributeMatches,
          registration.params, registration.context, registration.pluginIds, registration.disclosureCounts,
          registration.issuer⟩).elim
  next hWidth => exact (hWidth registration.widths).elim

/-- The selected BBS proof, issuer and scope from the original registered
    presentation, with its selected device-plugin position. -/
structure CanonicalSelectedBbsReadback (r : BbsEphRequest limbs coreCount L)
    (envelope : Octets) (input : ByteArray) where
  presentation : PresentationReadback
  credential : PresentationCredential
  plugin : PresentationPlugin
  selected : SelectedCredential
  presentationRead : readAnnexPresentation r.scope.disclosureCounts r.scope.pluginIds input = some presentation
  credentialAt : presentation.credentials[r.layout.credentialIndex]? = some credential
  pluginAt : presentation.plugins[r.layout.pluginIndex]? = some plugin
  devicePlugin : plugin.id = octets "ecdsa-pop/1".toUTF8
  selectionRead : readSelectedCredential r.layout.credentialIndex envelope = some selected
  context : selected.context = r.scope.context
  issuer : selected.credential.issuerPk = r.scope.issuerKey
  issuerFrame : r.scope.issuerKey = octets (encodeBlsG2Point r.issuer.val)
  issuerNonidentity : r.issuer.val ≠ 0
  header : selected.credential.header = frameCredentialHeader L r.scope.issuerSchema
  committed : selected.credential.core.committed =
    (List.ofFn r.layout.layout.indexes).flatMap (fun index => frameUint 2 index.val)
  disclosures : List (Fin L × BLSScalar)
  disclosureCount : credential.disclosed.length = r.scope.disclosureIndexes.length
  disclosureMapRead : (r.scope.disclosureIndexes.zip credential.disclosed).mapM
    (fun (index, word) => (fun scalar => (index, scalar)) <$> r.disclosures index word) = some disclosures
  disclosed : readDisclosures L selected.credential.disclosed = some disclosures
  disclosedWidth : credential.disclosed.length ≤ L
  committedWidth : coreCount ≤ L - credential.disclosed.length
  words : BbsProofWords (L - credential.disclosed.length) coreCount
  proofFrame : credential.bbsProof = words.frame
  proofCanonical : words.Canonical
  commitments : words.commitmentBytes = selected.credential.core.points
  outer : EnvelopeReadback
  envelopeRead : readEnvelope envelope = some outer

/-- Independently obtained inputs for the selected credential and the
    EPH-only proof reader. The raw BBS proof and issuer key are supplied as
    canonical encodings, before either BLS reader has run. -/
structure CanonicalBbsEphReadback (r : BbsEphRequest limbs coreCount L)
    (envelope : Octets) (input : ByteArray) where
  presentation : PresentationReadback
  credential : PresentationCredential
  plugin : PresentationPlugin
  selected : SelectedCredential
  presentationRead : readAnnexPresentation r.scope.disclosureCounts r.scope.pluginIds input = some presentation
  credentialAt : presentation.credentials[r.layout.credentialIndex]? = some credential
  pluginAt : presentation.plugins[r.layout.pluginIndex]? = some plugin
  devicePlugin : plugin.id = octets "ecdsa-pop/1".toUTF8
  selectionRead : readSelectedCredential r.layout.credentialIndex envelope = some selected
  context : selected.context = r.scope.context
  issuer : selected.credential.issuerPk = r.scope.issuerKey
  issuerFrame : r.scope.issuerKey = octets (encodeBlsG2Point r.issuer.val)
  issuerNonidentity : r.issuer.val ≠ 0
  header : selected.credential.header = frameCredentialHeader L r.scope.issuerSchema
  committed : selected.credential.core.committed =
    (List.ofFn r.layout.layout.indexes).flatMap (fun index => frameUint 2 index.val)
  disclosures : List (Fin L × BLSScalar)
  disclosureCount : credential.disclosed.length = r.scope.disclosureIndexes.length
  disclosureMapRead : (r.scope.disclosureIndexes.zip credential.disclosed).mapM
    (fun (index, word) => (fun scalar => (index, scalar)) <$> r.disclosures index word) = some disclosures
  disclosed : readDisclosures L selected.credential.disclosed = some disclosures
  disclosedWidth : credential.disclosed.length ≤ L
  committedWidth : coreCount ≤ L - credential.disclosed.length
  words : BbsProofWords (L - credential.disclosed.length) coreCount
  proofFrame : credential.bbsProof = words.frame
  proofCanonical : words.Canonical
  commitments : words.commitmentBytes = selected.credential.core.points
  outer : EnvelopeReadback
  envelopeRead : readEnvelope envelope = some outer
  ephStatement : (concreteBindingCodec (reps := r.transfer.reps) r.layout r.nonce).Stmt
  ephFirst : (concreteBindingCodec (reps := r.transfer.reps) r.layout r.nonce).First
  ephResponses : DeviceResponses limbs r.transfer.reps
  ephRead : retainAnnexEPH r.transfer r.layout r.nonce (readBlsG1 true) readTomCompressed outer
    (bytes plugin.proof) = some (ephStatement, ephFirst, ephResponses)

/-- The actual registered reader consumes the canonical selected BBS words
    and the E2 issuer from the original presentation, with the supplied
    domain query answer and independent EPH-only read. -/
theorem readRegisteredBbsEphOutput_frame {base : BbsEphRequest limbs coreCount L}
    {request : AnnexPresentationRequest} {envelope : Octets} {input : ByteArray}
    (registration : AnnexRequestRegistration base request)
    (wire : CanonicalBbsEphReadback registration.native envelope input)
    (domain : BLSScalar)
    (hGenerators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
        (fun point => point != 0 && point != base.generators.P1)) = true ∧
      (base.generators.Q1 :: List.ofFn base.generators.H).Nodup)
    (hDomain : base.hashToScalar bbsDomainDst
      (bbsDomainPayload wire.selected.credential.issuerPk wire.selected.credential.header base.generators) = some domain) :
    ∃ output : BbsEphOutput registration.native,
      readRegisteredBbsEphOutput base request envelope input = some ⟨registration, output⟩ ∧
      output.envelope = envelope ∧ output.presentation = input ∧
      output.bbs.issuer = base.issuer ∧ output.bbs.proof = wire.words.nativeProof ∧
      output.bbs.statement.Abar = wire.words.firstPoints 0 ∧
      output.bbs.statement.Bbar = wire.words.firstPoints 1 ∧
      output.bbs.statement.D = wire.words.firstPoints 2 ∧
      output.bbs.statement.C = List.ofFn wire.words.commitments ∧
      output.bbs.statement.cidx = (List.ofFn base.layout.layout.indexes).map Fin.val ∧
      output.bbs.statement.ctx = framePresentationHeader (octets request.nonce) base.scope.context ∧
      output.retained.retained.2.statement = wire.ephStatement ∧
      output.retained.retained.2.wire.proof = bytes wire.plugin.proof ∧
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded
        (concreteBindingCodec (reps := base.transfer.reps) base.layout request.nonce)
        output.retained.retained.2.statement).coreCommitments = List.ofFn wire.words.commitments := by
  let r := registration.native
  have hProof : readBbsProofWords L wire.credential.disclosed.length coreCount wire.credential.bbsProof =
      some wire.words := by
    rw [wire.proofFrame]
    exact readBbsProofWords_frame wire.words wire.disclosedWidth wire.committedWidth r.width wire.proofCanonical
  have hCommitments : readBbsCommitmentBytes L wire.credential.disclosed.length coreCount wire.credential.bbsProof =
      some wire.selected.credential.core.points := by
    unfold readBbsCommitmentBytes
    rw [hProof, Option.map_some, wire.commitments]
  obtain ⟨eph, hEph, hStatement, hIssuer⟩ := retainConcreteAnnexEnvelope_of_issuerFrame
    wire.envelopeRead wire.selectionRead wire.ephRead base.issuer (wire.issuer.trans wire.issuerFrame)
    wire.issuerNonidentity
  let retained : RetainedPresentationEPH r.transfer r.layout r.nonce r.scope r.disclosures envelope input :=
    ⟨wire.presentation, wire.credential, wire.plugin, wire.selected, eph, wire.presentationRead,
      wire.credentialAt, wire.pluginAt, wire.devicePlugin, wire.selectionRead,
      ⟨wire.disclosures, wire.context, wire.issuer, wire.header, wire.committed,
        wire.disclosureCount, wire.disclosureMapRead, wire.disclosed, hCommitments⟩, hEph⟩
  obtain ⟨bbs, hBbs, hBbsIssuer, hBbsProof, hA, hB, hD, hC, hIndexes, hContext⟩ :=
    readBbsVerifierInput_frame retained
    base.generators base.pedersen base.hashToScalar domain wire.words wire.proofFrame wire.proofCanonical
    wire.disclosedWidth wire.committedWidth base.width hGenerators hDomain
  have hKey : bbs.issuer = base.issuer := hBbsIssuer.trans hIssuer
  let output : BbsEphOutput r := ⟨envelope, input, retained, bbs, retained.read, hBbs, hKey⟩
  refine ⟨output, ?_, rfl, rfl, hKey, hBbsProof, hA, hB, hD, hC, hIndexes, hContext, hStatement,
    (retainConcreteAnnexEnvelope_original hEph).2.2, (readBbsVerifierInput_commitmentPoints hBbs).trans hC⟩
  exact Option.bind_eq_some_iff.mpr ⟨registration, registration.read,
    Option.bind_eq_some_iff.mpr ⟨output, output.read, rfl⟩⟩

/-- Canonical source fields for the EPH proof at the selected plugin. The
    proof and message frames preserve the original bytes. The transfer E1
    words in the binding tail use the concrete BLS representation. -/
structure CanonicalSelectedEphFrame {r : BbsEphRequest limbs coreCount L}
    {envelope : Octets} {input : ByteArray}
    (wire : CanonicalSelectedBbsReadback r envelope input) where
  proof : EPHProofFrame limbs r.transfer.reps
  fits : proof.Fits r.transfer
  proofFrame : bytes wire.plugin.proof = proof.encode r.transfer
  message : ByteArray
  messageFrame : frameDeviceMessage (annexDeviceMessageFields r.layout r.nonce wire.outer proof.wire) =
    some message
  schemaWidth : wire.selected.credential.core.schemaWidth = L
  tom : Fin limbs → TomPoint
  tomFrame : proof.wire.tomCommitments = frameTomPointWords tom
  points : BindingTailPoints BlsG1 TomPoint limbs r.transfer.reps
  pointFrame : ConcreteBindingTailFrame points proof.wire.tail

/-- The selected BBS and EPH inputs prepared from the original registered
    presentation. The EPH-only read is derived from the canonical source
    fields, using the same ordered E1 commitments as the selected BBS proof.
    The E1/E2 interpretation and BBS domain answer enter as explicit byte
    and oracle conditions. -/
theorem readRegisteredBbsEphOutput_of_pointFrames {base : BbsEphRequest limbs coreCount L}
    {request : AnnexPresentationRequest} {envelope : Octets} {input : ByteArray}
    (registration : AnnexRequestRegistration base request)
    (wire : CanonicalSelectedBbsReadback registration.native envelope input)
    (frame : CanonicalSelectedEphFrame wire)
    (domain : BLSScalar)
    (hGenerators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
        (fun point => point != 0 && point != base.generators.P1)) = true ∧
      (base.generators.Q1 :: List.ofFn base.generators.H).Nodup)
    (hDomain : base.hashToScalar bbsDomainDst
      (bbsDomainPayload wire.selected.credential.issuerPk wire.selected.credential.header base.generators) = some domain) :
    ∃ output : BbsEphOutput registration.native,
      readRegisteredBbsEphOutput base request envelope input = some ⟨registration, output⟩ ∧
      output.envelope = envelope ∧ output.presentation = input ∧
      output.retained.selected = wire.selected ∧ output.retained.plugin = wire.plugin ∧
      output.bbs.issuer = base.issuer ∧ output.bbs.proof = wire.words.nativeProof ∧
      output.bbs.statement.Abar = wire.words.firstPoints 0 ∧
      output.bbs.statement.Bbar = wire.words.firstPoints 1 ∧
      output.bbs.statement.D = wire.words.firstPoints 2 ∧
      output.bbs.statement.C = List.ofFn wire.words.commitments ∧
      output.bbs.statement.cidx = (List.ofFn base.layout.layout.indexes).map Fin.val ∧
      output.bbs.statement.ctx = framePresentationHeader (octets request.nonce) base.scope.context ∧
      output.retained.retained.2.statement.val = frame.message ∧
      output.retained.retained.2.wire.proof = bytes wire.plugin.proof ∧
      registration.native.codec.hashIn output.retained.retained.2.statement
        output.retained.retained.2.wire.first = (frame.message, frame.proof.wire.tail) ∧
      DeviceCanonicalCodecs.First.decoded registration.native.codec output.retained.retained.2.wire.first =
        frame.points.announcements ∧
      output.retained.retained.2.wire.responses = frame.proof.responses ∧
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded registration.native.codec
        output.retained.retained.2.statement).coreCommitments = List.ofFn wire.words.commitments := by
  let r := registration.native
  let core : CoreView BlsG1 L coreCount := ⟨r.layout.layout.indexes, wire.words.commitments⟩
  have hCoreWords : wire.selected.credential.core.points = frameBlsCorePointWords core.commitments :=
    wire.commitments.symm.trans wire.proofCanonical.commitmentFrame
  have hLimit : L ≤ 256 ^ 2 := r.width.trans (by decide)
  obtain ⟨s, first, retained, hEph, hRetention, hStatement, hFirst, _, _, hResponse, hKey, _, _, hFirstDecoded⟩ :=
    retainConcreteAnnexEnvelope_of_pointFrames wire.envelopeRead wire.selectionRead
      frame.proof frame.fits frame.proofFrame frame.messageFrame core frame.tom frame.schemaWidth hLimit
      wire.committed rfl hCoreWords frame.tomFrame frame.points frame.pointFrame
      r.issuer (wire.issuer.trans wire.issuerFrame) wire.issuerNonidentity
  let assembled : CanonicalBbsEphReadback r envelope input :=
    { wire with ephStatement := s, ephFirst := first, ephResponses := frame.proof.responses, ephRead := hEph }
  obtain ⟨output, hRead, hEnvelope, hInput, hIssuer, hBbs, hA, hB, hD, hC, hIndexes, hContext, _, hProof, hCommitments⟩ :=
    readRegisteredBbsEphOutput_frame registration assembled domain hGenerators hDomain
  have hOriginalPresentation :=
    (congrArg (readAnnexPresentation r.scope.disclosureCounts r.scope.pluginIds) hInput).symm.trans
      output.retained.presentationRead
  have hPres := Option.some.inj (hOriginalPresentation.symm.trans wire.presentationRead)
  have hPluginRead := output.retained.pluginAt
  rw [hPres] at hPluginRead
  have hPlugin := Option.some.inj (hPluginRead.symm.trans wire.pluginAt)
  have hSelect :=
    (congrArg (readSelectedCredential r.layout.credentialIndex) hEnvelope).symm.trans
      output.retained.selectionRead
  have hSelected := Option.some.inj (hSelect.symm.trans wire.selectionRead)
  have hRetentionInputs := congrArg₂ (retainConcreteAnnexEnvelope r.transfer r.layout r.nonce)
    hEnvelope (congrArg (fun plugin : PresentationPlugin => bytes plugin.proof) hPlugin)
  have hRetained := Option.some.inj ((output.retained.retentionRead.symm.trans hRetentionInputs).trans hRetention)
  have hBytes : s.val = frame.message := congrArg Prod.fst hKey
  refine ⟨output, hRead, hEnvelope, hInput, hSelected, hPlugin, hIssuer, hBbs, hA, hB, hD, hC, hIndexes,
    hContext, ?_, hProof, ?_, ?_, ?_, hCommitments⟩
  · rw [hRetained, hStatement, hBytes]
  · rw [hRetained, hFirst]
    rw [← hStatement] at hKey
    exact hKey
  · rw [hRetained, hFirst]
    exact hFirstDecoded
  · rwa [hRetained]

/-- Recover the native announcements from a retained statement's exact message
    and decoded binding tail. The ordered Tom limbs come from that message. -/
theorem CanonicalSelectedEphFrame.nativeFirst_of_retained {limbs coreCount L : Nat}
    {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}
    {wire : CanonicalSelectedBbsReadback r envelope input} (frame : CanonicalSelectedEphFrame wire)
    (statement : r.codec.Stmt) (first : r.codec.First)
    (hMessage : statement.val = frame.message)
    (hFirst : DeviceCanonicalCodecs.First.decoded r.codec first = frame.points.announcements) :
    r.codec.nativeFirst statement first = frame.points.announcements.withTom frame.tom := by
  let core : CoreView BlsG1 L coreCount := ⟨r.layout.layout.indexes, wire.words.commitments⟩
  let fields := annexDeviceMessageFields r.layout r.nonce wire.outer frame.proof.wire
  have hCoreWords : wire.selected.credential.core.points = frameBlsCorePointWords core.commitments :=
    wire.commitments.symm.trans wire.proofCanonical.commitmentFrame
  have hFields : readMessageFields frame.message = some fields := readMessageFields_frame frame.messageFrame
  have hSelectedEnv : readSelectedCredential r.layout.credentialIndex fields.env = some wire.selected := by
    change readSelectedCredential r.layout.credentialIndex (frameEnvelope wire.outer) = _
    rw [readEnvelope_reframe wire.envelopeRead]
    exact wire.selectionRead
  have hParseFrame :=
    readConcreteParsedMessage_frame (request := r.layout) core frame.tom hFields hSelectedEnv frame.schemaWidth
      (r.width.trans (by decide)) wire.committed rfl hCoreWords frame.tomFrame
  obtain ⟨parsed, hParsed, hDecoded⟩ := retainedStatement r.layout r.nonce (readBlsG1 true) readTomCompressed
    (readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed) statement
  have hParseOriginal :=
    (congrArg (readParsedMessage r.layout (readBlsG1 true) readTomCompressed) hMessage).trans hParseFrame
  have hParsedExact := Option.some.inj (hParsed.symm.trans hParseOriginal)
  have hTom : (DeviceCanonicalCodecs.Stmt.decoded r.codec statement).tom = frame.tom := by
    change (DeviceCanonicalCodecs.Stmt.decoded
      (codec r.layout r.nonce (readBlsG1 true) readTomCompressed
        (readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed)) statement).tom = _
    rw [hDecoded, hParsedExact]
    rfl
  rw [DeviceCanonicalCodecs.nativeFirst, hFirst, hTom]

end DeviceBinding.AcceptedTranscript
