-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedWireLiveAuthentication
import DeviceBinding.AcceptedBlsPoints
import DeviceBinding.AcceptedTomPoint

namespace DeviceBinding.AcceptedTranscript

open Socket OracleComp OracleSpec

private theorem encodedReadCommitments (words : List Octets) (points : List BlsG1)
    (h : words.mapM (fun word => readBlsG1 true (bytes word)) = some points) :
    points.flatMap (fun point => octets (encodeBlsG1Point point.val)) = words.flatten := by
  induction words generalizing points with
  | nil =>
    cases Option.some.inj h
    rfl
  | cons word words ih =>
    rw [List.mapM_cons] at h
    obtain ⟨point, hp, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, ht, heq⟩ := Option.bind_eq_some_iff.mp hrest
    cases Option.some.inj heq
    have horiginal : octets (encodeBlsG1Point point.val) = word := by
      rw [(readBlsG1_checked hp).1]
      simp [bytes, octets]
    simp [horiginal, ih _ ht]

/-- The canonical re-encodings of the concrete group elements recover all of
    the selected credential's original `D` bytes in core order. -/
theorem readBlsCore_encodePoints {schemaWidth coreCount : Nat} {raw : CredentialFields}
    {view : CoreView BlsG1 schemaWidth coreCount}
    (h : readCore (readBlsG1 true) schemaWidth coreCount raw = some view) :
    (List.ofFn view.commitments).flatMap (fun point => octets (encodeBlsG1Point point.val)) = raw.points := by
  obtain ⟨_, ⟨_, words, _, _, _, _, hbytes, _, _, hpoints⟩⟩ := readCore_provenance h
  exact (encodedReadCommitments _ _ hpoints).trans hbytes

/-- Read the E2 issuer key from the selected credential in a device message. -/
def readCredentialIssuerKey (credential : Nat) (message : ByteArray) : Option BlsG2 := do
  let fields ← readMessageFields message
  let selected ← readSelectedCredential credential fields.env
  readBlsIssuerKey (bytes selected.credential.issuerPk)

abbrev concreteBindingCodec {limbs reps coreCount L : Nat}
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray) :=
  bindingCodec (reps := reps) request nonce (readBlsG1 true) readTomCompressed

/-- The concrete wire reader's retained statement, proof and selected issuer
    point. Its checked proof can be used as an input to `WirePorts`. -/
structure ConcreteRetainedEPH {limbs coreCount L : Nat} (cfg : TransferConfig)
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray) (outer : EnvelopeReadback) where
  statement : (concreteBindingCodec (reps := cfg.reps) request nonce).Stmt
  wire : CheckedEPH cfg request nonce (readBlsG1 true) readTomCompressed statement
  issuer : BlsG2
  issuerRead : readCredentialIssuerKey request.credentialIndex statement.val = some issuer
  canonicalEnvelope : octets (DeviceCanonicalCodecs.Stmt.decoded
    (concreteBindingCodec (reps := cfg.reps) request nonce) statement).env = frameEnvelope outer

/-- Frame the verifier data, retain the original EPH proof using the concrete
    curve readers, and read the selected credential's nonidentity E2 key. -/
def retainConcreteAnnexEPH {limbs coreCount L : Nat} (cfg : TransferConfig)
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray)
    (outer : EnvelopeReadback) (proof : ByteArray) :
    Option (ConcreteRetainedEPH cfg request nonce outer) :=
  match h : retainAnnexEPH cfg request nonce (readBlsG1 true) readTomCompressed outer proof with
  | none => none
  | some (statement, first, responses) =>
    match hi : readCredentialIssuerKey request.credentialIndex statement.val with
    | none => none
    | some issuer =>
      let origin := retainAnnexEPH_envelope h
      some ⟨statement, ⟨proof, first, responses, origin.1⟩, issuer, hi, origin.2⟩

theorem retainConcreteAnnexEPH_proof {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce proof : ByteArray} {outer : EnvelopeReadback}
    {retained : ConcreteRetainedEPH cfg request nonce outer}
    (h : retainConcreteAnnexEPH cfg request nonce outer proof = some retained) :
    retained.wire.proof = proof := by
  unfold retainConcreteAnnexEPH at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases Option.some.inj h
      rfl

/-- Read the Annex verifier's serialized envelope, then retain the original
    EPH proof using the concrete point readers. -/
def retainConcreteAnnexEnvelope {limbs coreCount L : Nat} (cfg : TransferConfig)
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray)
    (envelope : Octets) (proof : ByteArray) :
    Option ((outer : EnvelopeReadback) × ConcreteRetainedEPH cfg request nonce outer) := do
  let outer ← readEnvelope envelope
  let retained ← retainConcreteAnnexEPH cfg request nonce outer proof
  pure ⟨outer, retained⟩

/-- The retained verifier inputs preserve the original accepted envelope and
    proof byte sequences. The parsed envelope also determines all its frames. -/
theorem retainConcreteAnnexEnvelope_original {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce proof : ByteArray} {envelope : Octets}
    {retained : (outer : EnvelopeReadback) × ConcreteRetainedEPH cfg request nonce outer}
    (h : retainConcreteAnnexEnvelope cfg request nonce envelope proof = some retained) :
    readEnvelope envelope = some retained.1 ∧
    octets (DeviceCanonicalCodecs.Stmt.decoded
      (concreteBindingCodec (reps := cfg.reps) request nonce) retained.2.statement).env = envelope ∧
    retained.2.wire.proof = proof := by
  obtain ⟨outer, hOuter, hRest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨result, hResult, hSome⟩ := Option.bind_eq_some_iff.mp hRest
  cases Option.some.inj hSome
  exact ⟨hOuter, result.canonicalEnvelope.trans (readEnvelope_reframe hOuter),
    retainConcreteAnnexEPH_proof hResult⟩

/-- A successful EPH-only read extends to the concrete envelope reader when
    the selected key bytes are the canonical encoding of this issuer. -/
theorem retainConcreteAnnexEnvelope_of_issuerFrame {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce proof : ByteArray} {envelope : Octets}
    {outer : EnvelopeReadback} {selected : SelectedCredential}
    {s : (concreteBindingCodec (reps := cfg.reps) request nonce).Stmt}
    {first : (concreteBindingCodec (reps := cfg.reps) request nonce).First}
    {responses : DeviceResponses limbs cfg.reps}
    (hEnvelope : readEnvelope envelope = some outer)
    (hSelected : readSelectedCredential request.credentialIndex envelope = some selected)
    (hEph : retainAnnexEPH cfg request nonce (readBlsG1 true) readTomCompressed outer proof =
      some (s, first, responses))
    (issuer : BlsG2) (hIssuer : selected.credential.issuerPk = octets (encodeBlsG2Point issuer.val))
    (hNonidentity : issuer.val ≠ 0) :
    ∃ retained, retainConcreteAnnexEnvelope cfg request nonce envelope proof = some retained ∧
      retained.2.statement = s ∧ retained.2.issuer = issuer := by
  have origin := retainAnnexEPH_envelope hEph
  obtain ⟨parsed, hp, hd⟩ := retainedStatement request nonce (readBlsG1 true) readTomCompressed
    (readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed) s
  have hEnv : parsed.fields.env = envelope := by
    have h := origin.2.trans (readEnvelope_reframe hEnvelope)
    change octets (DeviceCanonicalCodecs.Stmt.decoded
      (codec request nonce (readBlsG1 true) readTomCompressed
        (readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed)) s).env = envelope at h
    simpa [hd, ParsedMessage.deviceMessage, bytes, octets] using h
  have hRead : readCredentialIssuerKey request.credentialIndex s.val = some issuer := by
    unfold readCredentialIssuerKey
    rw [(readParsedMessage_provenance hp).1]
    change (readSelectedCredential request.credentialIndex parsed.fields.env >>= fun selected =>
      readBlsIssuerKey (bytes selected.credential.issuerPk)) = _
    rw [hEnv, hSelected]
    change readBlsIssuerKey (bytes selected.credential.issuerPk) = some issuer
    rw [hIssuer, bytes_octets]
    exact readBlsIssuerKey_encode issuer hNonidentity
  let concrete : ConcreteRetainedEPH cfg request nonce outer :=
    ⟨s, ⟨proof, first, responses, origin.1⟩, issuer, hRead, origin.2⟩
  refine ⟨⟨outer, concrete⟩, ?_, rfl, rfl⟩
  refine Option.bind_eq_some_iff.mpr ⟨outer, hEnvelope,
    Option.bind_eq_some_iff.mpr ⟨concrete, ?_, rfl⟩⟩
  unfold retainConcreteAnnexEPH
  split
  next h => rw [hEph] at h; cases h
  next s' first' responses' h =>
    have hSame := Option.some.inj (h.symm.trans hEph)
    cases hSame
    split
    next hi => rw [hRead] at hi; cases hi
    next issuer' hi =>
      have hIssuerSame := Option.some.inj (hi.symm.trans hRead)
      subst issuer'
      rfl

/-- Reconstruct the EPH-only output at the concrete byte entry point. The
    original proof and signing input, decoded EPH fields, and selected issuer
    survive the read. The separate statement and first-message reads isolate
    the point-codec correspondence from proof and envelope framing. -/
theorem retainConcreteAnnexEnvelope_of_ephFrame {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce proof message : ByteArray} {envelope : Octets}
    {outer : EnvelopeReadback} {selected : SelectedCredential}
    (hEnvelope : readEnvelope envelope = some outer)
    (hSelected : readSelectedCredential request.credentialIndex envelope = some selected)
    (p : EPHProofFrame limbs cfg.reps) (h : p.Fits cfg) (hProof : proof = p.encode cfg)
    (hMessage : frameDeviceMessage (annexDeviceMessageFields request nonce outer p.wire) = some message)
    (parsed : ParsedMessage BlsG1 TomPoint request)
    (hParsed : readParsedMessage request (readBlsG1 true) readTomCompressed message = some parsed)
    (points : BindingTailPoints BlsG1 TomPoint limbs cfg.reps)
    (hPoints : readBindingTailPoints readP256Compressed (readBlsG1 true) readTomCompressed p.wire.tail =
      some points)
    (issuer : BlsG2) (hIssuer : selected.credential.issuerPk = octets (encodeBlsG2Point issuer.val))
    (hNonidentity : issuer.val ≠ 0) :
    ∃ (s : (concreteBindingCodec (reps := cfg.reps) request nonce).Stmt)
      (first : (concreteBindingCodec (reps := cfg.reps) request nonce).First)
      (retained : (outer : EnvelopeReadback) × ConcreteRetainedEPH cfg request nonce outer),
      retainAnnexEPH cfg request nonce (readBlsG1 true) readTomCompressed outer proof =
        some (s, first, p.responses) ∧
      retainConcreteAnnexEnvelope cfg request nonce envelope proof = some retained ∧
      retained.2.statement = s ∧ retained.2.issuer = issuer ∧ retained.2.wire.proof = proof ∧
      retained.2.wire.first = first ∧ retained.2.wire.responses = p.responses ∧
      (concreteBindingCodec request nonce).hashIn s first = (message, p.wire.tail) ∧
      DeviceCanonicalCodecs.Stmt.decoded (concreteBindingCodec request nonce) s = parsed.deviceMessage ∧
      DeviceCanonicalCodecs.First.decoded (concreteBindingCodec request nonce) first = points.announcements := by
  obtain ⟨s, first, hEph, hExact, hStatement, hFirst⟩ :=
    retainAnnexEPH_frame p h hProof hMessage parsed hParsed points hPoints
  obtain ⟨retained, hRetained, hs, hi⟩ :=
    retainConcreteAnnexEnvelope_of_issuerFrame hEnvelope hSelected hEph issuer hIssuer hNonidentity
  have hOriginal := (retainConcreteAnnexEnvelope_original hRetained).2.2
  have hRetainedWire := retained.2.wire.parsed
  have hStatementBytes := congrArg Subtype.val hs
  rw [hStatementBytes, hOriginal] at hRetainedWire
  have hEqual := Option.some.inj (hRetainedWire.symm.trans (retainAnnexEPH_envelope hEph).1)
  have hFirstEq := congrArg (fun t => t.2.1) hEqual
  have hResponseEq := congrArg (fun t => t.2.2) hEqual
  exact ⟨s, first, retained, hEph, hRetained, hs, hi, hOriginal, hFirstEq, hResponseEq,
    hExact, hStatement, hFirst⟩

/-- Both BLS readings come from the same credential of the retained statement.
    Re-encoding the issuer point and ordered commitment vector recovers their
    exact original byte fields. -/
theorem ConcreteRetainedEPH.blsInputs_exact {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce : ByteArray} {outer : EnvelopeReadback}
    (retained : ConcreteRetainedEPH cfg request nonce outer) :
    ∃ (parsed : ParsedMessage BlsG1 TomPoint request) (selected : SelectedCredential),
      readParsedMessage request (readBlsG1 true) readTomCompressed retained.statement.val = some parsed ∧
      readSelectedCredential request.credentialIndex parsed.fields.env = some selected ∧
      readBlsIssuerKey (bytes selected.credential.issuerPk) = some retained.issuer ∧
      encodeBlsG2Point retained.issuer.val = bytes selected.credential.issuerPk ∧
      parsed.coreCommitments.flatMap (fun point => octets (encodeBlsG1Point point.val)) =
        selected.credential.core.points := by
  obtain ⟨parsed, hp, _⟩ := retainedStatement request nonce (readBlsG1 true) readTomCompressed
    (readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed) retained.statement
  obtain ⟨selected, hs, hc⟩ := readParsedMessage_selectedCredential hp
  have hf := (readParsedMessage_provenance hp).1
  have hi : readBlsIssuerKey (bytes selected.credential.issuerPk) = some retained.issuer := by
    simpa [readCredentialIssuerKey, hf, hs] using retained.issuerRead
  exact ⟨parsed, selected, hp, hs, hi, (readBlsIssuerKey_checked hi).1, readBlsCore_encodePoints hc⟩

/-- The wire ports with the concrete E1 and Tom-256 readers. -/
abbrev ConcreteWirePorts {limbs coreCount L : Nat} (I : Issuer BLSScalar BlsG1 L)
    (pg : PedGens BlsG1) (cfg : TransferConfig) (request : RegisteredRequest limbs coreCount L)
    (nonce : ByteArray) (Out : Type) :=
  WirePorts I pg cfg request nonce (readBlsG1 true) readTomCompressed Out

/-- When the BBS port uses the produced statement, its actual commitment
    projection re-encodes to the exact selected `D` bytes in the original
    Annex envelope. The same credential supplies the checked issuer point. -/
theorem WirePorts.verifierReadsConcreteEnvelope {limbs coreCount L : Nat} {Out : Type}
    {I : Issuer BLSScalar BlsG1 L} {pg : PedGens BlsG1} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce proof : ByteArray} {envelope : Octets}
    (p : ConcreteWirePorts I pg cfg request nonce Out) (o : Out)
    {retained : (outer : EnvelopeReadback) × ConcreteRetainedEPH cfg request nonce outer}
    (h : retainConcreteAnnexEnvelope cfg request nonce envelope proof = some retained)
    (hStatement : p.statement ((p.scalar 0).statement o) = retained.2.statement)
    (hProof : (p.wire o).proof = retained.2.wire.proof) :
    let v := p.retained.verifier
    (p.wire o).proof = proof ∧
    ∃ selected,
      readSelectedCredential request.credentialIndex envelope = some selected ∧
      readBlsIssuerKey (bytes selected.credential.issuerPk) = some retained.2.issuer ∧
      encodeBlsG2Point retained.2.issuer.val = bytes selected.credential.issuerPk ∧
      (v.core.commitments ((v.scalar 0).statement o)).flatMap
        (fun point => octets (encodeBlsG1Point point.val)) = selected.credential.core.points := by
  obtain ⟨_, hEnv, hOriginal⟩ := retainConcreteAnnexEnvelope_original h
  obtain ⟨parsed, selected, hParse, hSelect, hKey, hKeyBytes, hD⟩ := retained.2.blsInputs_exact
  have hEnvFields := (retainedStatement request nonce (readBlsG1 true) readTomCompressed
    (readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed) retained.2.statement).choose_spec
  have hParsed : (retainedStatement request nonce (readBlsG1 true) readTomCompressed
    (readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed) retained.2.statement).choose = parsed :=
    Option.some.inj (hEnvFields.1.symm.trans hParse)
  have hMsg : DeviceCanonicalCodecs.Stmt.decoded
      (concreteBindingCodec (reps := cfg.reps) request nonce) retained.2.statement = parsed.deviceMessage :=
    hEnvFields.2.trans (congrArg ParsedMessage.deviceMessage hParsed)
  have hFields : octets (DeviceCanonicalCodecs.Stmt.decoded
      (concreteBindingCodec (reps := cfg.reps) request nonce) retained.2.statement).env = parsed.fields.env := by
    rw [hMsg]
    simp [ParsedMessage.deviceMessage, bytes, octets]
  obtain ⟨portParsed, _, hPortParse, _, _, hCommitments⟩ := p.verifierReadsCredential o
  change readParsedMessage request (readBlsG1 true) readTomCompressed
    (p.statement ((p.scalar 0).statement o)).val = some portParsed at hPortParse
  rw [hStatement, hParse] at hPortParse
  cases Option.some.inj hPortParse
  refine ⟨hProof.trans hOriginal, selected, ?_, hKey, hKeyBytes, ?_⟩
  · rwa [← hEnv, hFields]
  · rw [hCommitments, hD]

/-- For concrete E2 keys the existing accepted byte comparison identifies
    the very issuer point used by the BBS port. -/
theorem WirePorts.credentialScope_issuerPoint {limbs coreCount L : Nat} {Out : Type}
    {I : Issuer BLSScalar BlsG1 L} {pg : PedGens BlsG1} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce context : ByteArray}
    (p : ConcreteWirePorts I pg cfg request nonce Out) (o : Out) (issuerPoint : I.PK → BlsG2)
    {issuer : BlsG2}
    (hRead : readCredentialIssuerKey request.credentialIndex (p.statement ((p.scalar 0).statement o)).val =
      some issuer)
    (hAccept : (p.withCredentialScope context (fun key => encodeBlsG2Point (issuerPoint key).val)).acceptable o = true) :
    issuer = issuerPoint (p.bbs.pk ((p.scalar 0).statement o)) := by
  obtain ⟨fields, selected, hFields, hSelected, _, hKey⟩ :=
    checkCredentialScope_spec.mp (Bool.and_eq_true_iff.mp hAccept).2
  unfold readCredentialIssuerKey at hRead
  rw [hFields] at hRead
  change (readSelectedCredential request.credentialIndex fields.env >>= fun entry =>
    readBlsIssuerKey (bytes entry.credential.issuerPk)) = some issuer at hRead
  rw [hSelected] at hRead
  change readBlsIssuerKey (bytes selected.credential.issuerPk) = some issuer at hRead
  rw [hKey] at hRead
  exact readBlsIssuerKey_eq_of_encode hRead

/-- Specialize the scoped live credential bound to the concrete wire readers
    and registered Tom-256 generators. BBS and scalar extraction still use
    the hypotheses of the existing verifier ports. -/
abbrev concreteScopedWireLiveCredentialAuthentication {limbs coreCount L : Nat}
    {Out Nonce State : Type} [SampleableType Nonce] {profile : Profile} {cfg : TransferConfig}
    {I : Issuer BLSScalar BlsG1 L} {pg : PedGens BlsG1} {request : RegisteredRequest limbs coreCount L}
    (messageHash : ByteArray → P256Scalar) :=
  scopedWireLiveCredentialAuthentication (profile := profile) (cfg := cfg) (I := I) (pg := pg)
    (request := request) (Out := Out) (Nonce := Nonce) (State := State)
    (g1 := readBlsG1 true) (tom := readTomCompressed) messageHash tomGT tomHT

end DeviceBinding.AcceptedTranscript
