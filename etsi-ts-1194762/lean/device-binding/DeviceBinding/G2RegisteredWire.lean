-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9WireOutput

/-! # Framing the honest four-slot presentation in request order -/

namespace DeviceBinding.AcceptedTranscript.G2

open G9

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {limbs coreCount L k : Nat}
variable {base : BbsEphRequest limbs coreCount L}
variable {date : DateRangePortConfig coreCount} {pm : PolynomialPseudonymPortConfig coreCount k}

/-- Inputs available before the proof challenges. The disclosure bytes and scalar openings have
    already passed the registered issuer's encoders. -/
structure RegisteredFrameContext (base : BbsEphRequest limbs coreCount L)
    (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k) where
  request : AnnexPresentationRequest
  oneCredential : request.credentials.length = 1
  threePlugins : request.plugins.length = 3
  /-- Bound on the canonical encoding supplied by ACL2 ev-encode-schema-octets.
      The digest check uses the actual hash parameter at registration. -/
  schemaSize : base.scope.issuerSchema.length < 9000
  registration : AnnexRequestRegistration base request
  pluginBinding : ScalarPluginRequestBinding base request date pm
  disclosedBytes : List Octets
  count : [disclosedBytes.length] = base.scope.disclosureCounts
  indexCount : disclosedBytes.length = base.scope.disclosureIndexes.length
  disclosed : List (Fin L × BLSScalar)
  disclosureRead : (base.scope.disclosureIndexes.zip disclosedBytes).mapM
    (fun (index, word) => (fun scalar => (index, scalar)) <$> base.disclosures index word) = some disclosed
  disclosureOrder : disclosed.Pairwise (fun left right => left.1 < right.1)
  issuerFrame : base.scope.issuerKey = octets (encodeBlsG2Point base.issuer.val)
  issuerNonidentity : base.issuer.val ≠ 0

variable (ctx : RegisteredFrameContext base date pm)

include ctx in
theorem RegisteredFrameContext.credentialIndex : base.layout.credentialIndex = 0 := by
  by_contra different
  have outOfRange : ctx.request.credentials.length ≤ base.layout.credentialIndex := by
    rw [ctx.oneCredential]
    omega
  have linked := ctx.registration.issuer
  rw [ctx.registration.credential, List.getElem?_eq_none outOfRange] at linked
  cases linked

/-- This frame depends on the public core commitments and disclosures before the prover queries
    the plugin challenges. -/
def RegisteredFrameContext.credentialFields (points : Fin coreCount → BlsG1) : CredentialReadback :=
  ⟨base.scope.issuerKey, frameCredentialHeader L base.scope.issuerSchema, frameDisclosures ctx.disclosed,
    ⟨L, (List.ofFn base.layout.layout.indexes).flatMap (fun index => frameUint 2 index.val),
      frameBbsPointWords points⟩⟩

def RegisteredFrameContext.outer (points : Fin coreCount → BlsG1) : EnvelopeReadback :=
  ⟨ctx.request.context, [frameCredential (ctx.credentialFields points)]⟩

def RegisteredFrameContext.envelope (points : Fin coreCount → BlsG1) : Octets :=
  frameEnvelope (ctx.outer points)

private def dateId : Octets := octets "date-range/1".toUTF8
private def pmId : Octets := octets "pseudonym/1".toUTF8
private def deviceId : Octets := octets "ecdsa-pop/1".toUTF8

/-- The order comes directly from the registered request list. -/
def RegisteredFrameContext.pluginRows (dateWords pmWords ephWords : Octets) : List PresentationPlugin :=
  ctx.request.plugins.map fun entry =>
    ⟨entry.id, if entry.id = dateId then dateWords else if entry.id = pmId then pmWords else ephWords⟩

private theorem id_ne_device : deviceId ≠ dateId ∧ deviceId ≠ pmId := by decide
private theorem pm_ne_date : pmId ≠ dateId := by decide

theorem RegisteredFrameContext.dateRow (dateWords pmWords ephWords : Octets) :
    (ctx.pluginRows dateWords pmWords ephWords)[date.context.index.val]? = some ⟨dateId, dateWords⟩ := by
  simp [RegisteredFrameContext.pluginRows, ctx.pluginBinding.dateEntry, dateId]

theorem RegisteredFrameContext.pseudonymRow (dateWords pmWords ephWords : Octets) :
    (ctx.pluginRows dateWords pmWords ephWords)[pm.context.index.val]? = some ⟨pmId, pmWords⟩ := by
  simp only [RegisteredFrameContext.pluginRows, List.getElem?_map, ctx.pluginBinding.pseudonymEntry, Option.map_some]
  change some (PresentationPlugin.mk pmId (if pmId = dateId then dateWords else if pmId = pmId then pmWords else ephWords)) = _
  rw [ite_eq_right pm_ne_date, ite_eq_left rfl]

theorem RegisteredFrameContext.deviceRow (dateWords pmWords ephWords : Octets) :
    (ctx.pluginRows dateWords pmWords ephWords)[base.layout.pluginIndex]? = some ⟨deviceId, ephWords⟩ := by
  simp only [RegisteredFrameContext.pluginRows, List.getElem?_map, ctx.registration.entryAt, Option.map_some,
    ctx.registration.deviceId]
  change some (PresentationPlugin.mk deviceId (if deviceId = dateId then dateWords else if deviceId = pmId then pmWords else ephWords)) = _
  rw [ite_eq_right id_ne_device.1, ite_eq_right id_ne_device.2]

variable (words : BbsProofWords (L - ctx.disclosedBytes.length) coreCount)

/-- The full registered disclosure table, indexed in the issuer's signed-vector order. -/
def RegisteredFrameContext.bbsStatement (domain : BLSScalar) : BbsPortStatement L coreCount :=
  ⟨fun i => (ctx.disclosed.find? (fun entry => entry.1 == i)).map Prod.snd,
    words.firstPoints 0, words.firstPoints 1, words.firstPoints 2, words.commitments, domain⟩

def RegisteredFrameContext.raw (dateWords pmWords ephWords : Octets) : PresentationReadback :=
  ⟨[⟨ctx.disclosedBytes, words.frame⟩], ctx.pluginRows dateWords pmWords ephWords⟩

def RegisteredFrameContext.presentation (dateWords pmWords ephWords : Octets) : ByteArray :=
  bytes (frameAnnexPresentation (ctx.raw words dateWords pmWords ephWords))

/-- The wire-size obligations for the original framing layer. -/
structure RegisteredFrameBounds (dateWords pmWords ephWords : Octets) : Prop where
  context : ctx.request.context.length < 256 ^ 4
  credential : (frameCredential (ctx.credentialFields words.commitments)).length < 256 ^ 4
  presentation : (ctx.presentation words dateWords pmWords ephWords).size ≤ 2 ^ 22
  rawCredential : (PresentationCredential.mk ctx.disclosedBytes words.frame).fitsFrame
  plugins : ∀ row ∈ ctx.pluginRows dateWords pmWords ephWords, row.fitsFrame

variable {dateWords pmWords ephWords : Octets}

/-- Prepare the original BBS reader's concrete input from the independently framed credential and
    request-ordered plugin row. -/
def RegisteredFrameContext.canonicalBbs
    (bounds : RegisteredFrameBounds ctx words dateWords pmWords ephWords)
    (disclosedWidth : ctx.disclosedBytes.length ≤ L) (committedWidth : coreCount ≤ L - ctx.disclosedBytes.length)
    (canonical : words.Canonical) :
    CanonicalSelectedBbsReadback ctx.registration.native (ctx.envelope words.commitments)
      (ctx.presentation words dateWords pmWords ephWords) := by
  let outer := ctx.outer words.commitments
  let raw := ctx.raw words dateWords pmWords ephWords
  let credential : PresentationCredential := ⟨ctx.disclosedBytes, words.frame⟩
  let plugin : PresentationPlugin := ⟨deviceId, ephWords⟩
  have width : L < 256 ^ 2 := base.width.trans_lt (by decide)
  have readOuter : readEnvelope (ctx.envelope words.commitments) = some outer := by
    apply readEnvelope_frame
    · exact (by decide : 1 < 256)
    · exact bounds.context
    · intro entry hentry
      obtain rfl : entry = frameCredential (ctx.credentialFields words.commitments) := by
        simpa [outer, RegisteredFrameContext.outer] using hentry
      exact bounds.credential
  have byIndex : base.layout.credentialIndex = 0 := ctx.credentialIndex
  have readCredential : readSelectedCredential base.layout.credentialIndex (ctx.envelope words.commitments) =
      some ⟨outer.context, ctx.credentialFields words.commitments⟩ := by
    unfold RegisteredFrameContext.envelope
    apply readSelectedCredential_frame _ readOuter (readCredentialFields_frame_of_length _ width bounds.credential)
    simp [RegisteredFrameContext.outer, byIndex]
  have readPresentation : readAnnexPresentation base.scope.disclosureCounts base.scope.pluginIds
      (ctx.presentation words dateWords pmWords ephWords) = some raw := by
    refine readAnnexPresentation_frame (by simp [RegisteredFrameContext.presentation, raw, octets, bytes])
      bounds.presentation ?_ ?_ ?_ bounds.plugins ctx.count ?_
    · exact (by decide : 1 ≤ 1 ∧ 1 ≤ 8)
    · change (ctx.pluginRows dateWords pmWords ephWords).length ≤ 16
      simp [RegisteredFrameContext.pluginRows, ctx.threePlugins]
    · intro row member
      obtain rfl : row = credential := by simpa [raw, RegisteredFrameContext.raw, credential] using member
      exact bounds.rawCredential
    · change (ctx.pluginRows dateWords pmWords ephWords).map PresentationPlugin.id = _
      simpa only [RegisteredFrameContext.pluginRows, List.map_map, Function.comp_def] using ctx.registration.pluginIds
  exact {
    presentation := raw
    credential := credential
    plugin := plugin
    selected := ⟨outer.context, ctx.credentialFields words.commitments⟩
    presentationRead := readPresentation
    credentialAt := by
      change [credential][base.layout.credentialIndex]? = some credential
      rw [byIndex]
      rfl
    pluginAt := ctx.deviceRow dateWords pmWords ephWords
    devicePlugin := rfl
    selectionRead := readCredential
    context := ctx.registration.context
    issuer := rfl
    issuerFrame := ctx.issuerFrame
    issuerNonidentity := ctx.issuerNonidentity
    header := rfl
    committed := rfl
    disclosures := ctx.disclosed
    disclosureCount := ctx.indexCount
    disclosureMapRead := ctx.disclosureRead
    disclosed := readDisclosures_frame ctx.disclosed width.le ctx.disclosureOrder
    disclosedWidth := disclosedWidth
    committedWidth := committedWidth
    words := words
    proofFrame := rfl
    proofCanonical := canonical
    commitments := canonical.commitmentFrame
    outer := outer
    envelopeRead := readOuter }

/-- The issued EPH source supplies typed announcements and responses and the message assembled
    with this exact envelope, registered request and holder nonce. -/
structure RegisteredDeviceFrame (points : Fin coreCount → BlsG1)
    (proof : EPHProofFrame limbs base.transfer.reps) where
  fits : proof.Fits base.transfer
  message : ByteArray
  messageFrame : frameDeviceMessage
    (annexDeviceMessageFields base.layout ctx.request.nonce (ctx.outer points) proof.wire) = some message
  tom : Fin limbs → TomPoint
  tomFrame : proof.wire.tomCommitments = frameTomPointWords tom
  first : BindingTailPoints BlsG1 TomPoint limbs base.transfer.reps
  firstFrame : ConcreteBindingTailFrame first proof.wire.tail

def RegisteredFrameContext.nonce : PluginNonce :=
  ⟨octets ctx.request.nonce, ctx.request.checkWidths_bounds ctx.registration.widths |>.2.1⟩

/-- Both scalar statements are computed on the public data used before any plugin lookup. -/
def RegisteredFrameContext.scalarResult (points : Fin coreCount → BlsG1) (digest : ByteArray → BindingDigest)
    (dateProof : Agm.Range.Proof BLSScalar BlsG1) (nym : BlsG1) (pmProof : Pseudonym.Proof BLSScalar k) :
    OriginalScalarPlugins k :=
  let env := digest (bytes (ctx.envelope points))
  ⟨⟨points date.position, env, ctx.nonce⟩, dateProof, ⟨points ∘ pm.positions, nym, env, ctx.nonce⟩, pmProof⟩

/-- Reindex the ordinary prover's ordered digit list at the configured wire count. -/
def dateDigitsOf {n : Nat} (proof : Agm.Range.Proof BLSScalar BlsG1) (width : proof.digits.length = n)
    (i : Fin n) : BlsG1 × BLSScalar × BLSScalar × BLSScalar :=
  proof.digits[i.val]'(width.symm ▸ i.isLt)

theorem dateDigitsOf_toList {n : Nat} (proof : Agm.Range.Proof BLSScalar BlsG1)
    (width : proof.digits.length = n) :
    List.ofFn (dateDigitsOf proof width) = proof.digits := by
  apply List.ext_getElem
  · rw [List.length_ofFn, width]
  · intro j h₁ h₂
    simp [dateDigitsOf]

/-- A presentation built from the canonical honest proof words is returned by the original
    registered reader. The output retains the exact request, BBS fields, scalar proof statements
    and device proof bytes. -/
theorem readRegisteredWireOutput_honest
    (digest : ByteArray → BindingDigest) (schema : NamesSchema ctx.request base.scope.issuerSchema digest)
    (dateChallenge : BLSScalar) (dateDigits : Fin date.digitCount → BlsG1 × BLSScalar × BLSScalar × BLSScalar)
    (nym : BlsG1) (pmProof : Pseudonym.Proof BLSScalar k)
    (nonzeroNym : nym ≠ 0) (differentNym : nym ≠ pm.basePoint)
    (eph : EPHProofFrame limbs base.transfer.reps)
    (device : RegisteredDeviceFrame ctx words.commitments eph)
    (bounds : RegisteredFrameBounds ctx words (frameDateRangeProof dateChallenge dateDigits)
      (framePolynomialPseudonymProof nym pmProof) (octets (eph.encode base.transfer)))
    (disclosedWidth : ctx.disclosedBytes.length ≤ L) (committedWidth : coreCount ≤ L - ctx.disclosedBytes.length)
    (canonical : words.Canonical) (domain : BLSScalar)
    (generators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
        (fun point => point != 0 && point != base.generators.P1)) = true ∧
      (base.generators.Q1 :: List.ofFn base.generators.H).Nodup)
    (domainRead : base.hashToScalar bbsDomainDst
      (bbsDomainPayload base.scope.issuerKey (frameCredentialHeader L base.scope.issuerSchema) base.generators)
        = some domain) :
    let dateWords := frameDateRangeProof dateChallenge dateDigits
    let pmWords := framePolynomialPseudonymProof nym pmProof
    let ephWords := octets (eph.encode base.transfer)
    ∃ o : RegisteredWireOutput base date pm digest,
      readRegisteredWireOutput base date pm digest ctx.request (ctx.envelope words.commitments)
        (ctx.presentation words dateWords pmWords ephWords) = some o ∧
      o.request = ctx.request ∧
      o.scalarResult = ctx.scalarResult words.commitments digest ⟨dateChallenge, List.ofFn dateDigits⟩ nym pmProof ∧
      o.output.bbs.issuer = base.issuer ∧ o.output.bbs.proof = words.nativeProof ∧
      o.output.bbs.statement.Abar = words.firstPoints 0 ∧
      o.output.bbs.statement.Bbar = words.firstPoints 1 ∧
      o.output.bbs.statement.D = words.firstPoints 2 ∧
      o.output.bbs.statement.C = List.ofFn words.commitments ∧
      o.output.bbs.statement.cidx = (List.ofFn base.layout.layout.indexes).map Fin.val ∧
      o.output.bbs.statement.ctx = framePresentationHeader (octets ctx.request.nonce) base.scope.context ∧
      o.output.retained.retained.2.statement.val = device.message ∧
      o.output.retained.retained.2.wire.proof = eph.encode base.transfer ∧
      o.output.retained.retained.2.wire.responses = eph.responses ∧
      (deviceCodec base).mixedHashIn
        ((runtimeDevicePort base RegisteredWireOutput.original).statement o)
        ((runtimeDevicePort base RegisteredWireOutput.original).first o) = .inr (device.message, eph.wire.tail) ∧
      (deviceCodec base).nativeFirst
        ((runtimeDevicePort base RegisteredWireOutput.original).statement o)
        ((runtimeDevicePort base RegisteredWireOutput.original).first o) = device.first.announcements.withTom device.tom ∧
      o.output.bbs.statement.domain = domain ∧
      o.output.bbs.statement.disclosed = (List.ofFn fun i : Fin L =>
        (ctx.disclosed.find? (fun entry => entry.1 == i)).map Prod.snd) ∧
      BbsPortStatement.ofNative L coreCount o.output.bbs.statement = ctx.bbsStatement words domain ∧
      (DeviceCanonicalCodecs.Stmt.decoded (deviceCodec base)
        ((runtimeDevicePort base RegisteredWireOutput.original).statement o)).coreCommitments = words.commitments := by
  dsimp only
  let dateWords := frameDateRangeProof dateChallenge dateDigits
  let pmWords := framePolynomialPseudonymProof nym pmProof
  let ephWords := octets (eph.encode base.transfer)
  let wire := ctx.canonicalBbs words bounds disclosedWidth committedWidth canonical
  let frame : CanonicalSelectedEphFrame wire := {
    proof := eph
    fits := device.fits
    proofFrame := bytes_octets _
    message := device.message
    messageFrame := device.messageFrame
    schemaWidth := rfl
    tom := device.tom
    tomFrame := device.tomFrame
    points := device.first
    pointFrame := device.firstFrame }
  obtain ⟨out, originalRead, env, presentation, selected, _, issuer, bbsProof, hA, hB, hD, hC, hIndexes,
    hContext, message, ephProof, key, decodedFirst, ephResponses, deviceCore⟩ :=
    readRegisteredBbsEphOutput_of_pointFrames ctx.registration wire frame domain generators domainRead
  let scalar := ctx.scalarResult words.commitments digest ⟨dateChallenge, List.ofFn dateDigits⟩ nym pmProof
  have raw : out.retained.presentation = ctx.raw words dateWords pmWords ephWords := by
    have frameRead := (congrArg (readAnnexPresentation base.scope.disclosureCounts base.scope.pluginIds) presentation).trans
      wire.presentationRead
    exact Option.some.inj (out.retained.presentationRead.symm.trans frameRead)
  have readDate := ctx.dateRow dateWords pmWords ephWords
  have readPm := ctx.pseudonymRow dateWords pmWords ephWords
  have core : (BbsPortStatement.ofNative L coreCount out.bbs.statement).commitments = words.commitments := by
    funext j
    change out.bbs.statement.C.getD j.val 0 = _
    change out.bbs.statement.C = List.ofFn words.commitments at hC
    rw [hC]
    simp
  have selectedFields : out.retained.selected.credential = ctx.credentialFields words.commitments :=
    congrArg SelectedCredential.credential selected
  obtain ⟨_, _, _, _, _, _, _, _, _, outDisclosed, _, outDomain⟩ :=
    readBbsVerifierInput_original out.bbsRead
  have outDisclosureRead := out.retained.credentialMatch.disclosed
  rw [selectedFields] at outDisclosureRead outDomain
  have width : L ≤ 256 ^ 2 := base.width.trans (by decide)
  have disclosed : out.retained.credentialMatch.disclosures = ctx.disclosed :=
    Option.some.inj (outDisclosureRead.symm.trans (readDisclosures_frame ctx.disclosed width ctx.disclosureOrder))
  have disclosedTable : out.bbs.statement.disclosed = (List.ofFn fun i : Fin L =>
      (ctx.disclosed.find? (fun entry => entry.1 == i)).map Prod.snd) := by
    rw [outDisclosed, disclosed]
  have domainValue : out.bbs.statement.domain = domain := Option.some.inj (outDomain.symm.trans domainRead)
  have bbsStatement : BbsPortStatement.ofNative L coreCount out.bbs.statement = ctx.bbsStatement words domain := by
    change out.bbs.statement.Abar = words.firstPoints 0 at hA
    change out.bbs.statement.Bbar = words.firstPoints 1 at hB
    change out.bbs.statement.D = words.firstPoints 2 at hD
    have discloseFn : (fun i : Fin L => out.bbs.statement.disclosed.getD i.val none) =
        fun i => (ctx.disclosed.find? (fun entry => entry.1 == i)).map Prod.snd := by
      funext i
      rw [disclosedTable]
      simp
    have coreFn : (fun i : Fin coreCount => out.bbs.statement.C.getD i.val 0) = words.commitments := core
    unfold BbsPortStatement.ofNative RegisteredFrameContext.bbsStatement
    rw [discloseFn, hA, hB, hD, coreFn, domainValue]
  have scalarRead : readOriginalScalarPlugins date pm digest out = some scalar := by
    unfold readOriginalScalarPlugins
    rw [raw]
    simp only [RegisteredFrameContext.raw]
    simp only [Option.bind_eq_bind, readDate, readPm, Option.bind_some]
    simp only [dateId, pmId, ne_eq, not_true_eq_false, or_self, ite_false]
    simp only [dateWords, pmWords, readDateRangeProof_frame,
      readPolynomialPseudonymProof_frame _ _ _ nonzeroNym differentNym, Option.bind_some]
    have hn : (octets ctx.registration.native.nonce).length ≤ 64 := ctx.nonce.property
    rw [dite_eq_left hn, core]
    exact congrArg some (by rw [env]; rfl)
  let result : RegisteredWireOutput base date pm digest := {
    request := ctx.request
    oneCredential := ctx.oneCredential
    threePlugins := ctx.threePlugins
    schema := schema
    registration := ctx.registration
    pluginBinding := ctx.pluginBinding
    output := out
    canonicalEnvelope := env.trans (by rw [selected]; rfl)
    scalarResult := scalar
    scalarRead := scalarRead }
  have parsed := result.read
  change readRegisteredWireOutput base date pm digest ctx.request out.envelope out.presentation = some result at parsed
  rw [env, presentation] at parsed
  refine ⟨result, parsed, rfl, rfl, issuer, bbsProof, hA, hB, hD, hC, hIndexes,
    hContext, message, ephProof.trans (bytes_octets _), ephResponses, ?_, ?_, domainValue, disclosedTable, bbsStatement, ?_⟩
  · exact congrArg Sum.inr key
  · change (deviceCodec base).nativeFirst (toDeviceStmt base out.retained.retained.2.statement)
        out.retained.retained.2.wire.first = _
    exact (nativeFirst_original base (n := ctx.request.nonce) _ _).trans
      (frame.nativeFirst_of_retained _ _ message decodedFirst)
  · change (DeviceCanonicalCodecs.Stmt.decoded (deviceCodec base)
        (toDeviceStmt base out.retained.retained.2.statement)).coreCommitments = _
    have same := decoded_toDeviceStmt base (n := ctx.request.nonce) out.retained.retained.2.statement
    exact (congrArg (fun d => d.coreCommitments) same).trans (List.ofFn_injective deviceCore)

end DeviceBinding.AcceptedTranscript.G2
