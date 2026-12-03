-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedWireAuthentication
import DeviceBinding.AcceptedBlsPoints
import DeviceBinding.AcceptedTomPoint

namespace DeviceBinding.AcceptedTranscript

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

end DeviceBinding.AcceptedTranscript
