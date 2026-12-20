-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SelectedOriginalAuthentication

namespace DeviceBinding.AcceptedTranscript
open Socket CanonicalFourSlot

/-- The nonce range of the validated A.7.1 registered request. -/
abbrev AnnexVerifierNonce := {nonce : ByteArray // 16 ≤ nonce.size ∧ nonce.size ≤ 64}

/-- Embed the experiment's admitted nonce without replacing its bytes or
    choosing a sampling law. -/
def AnnexVerifierNonce.encode : AnnexVerifierNonce ↪ ByteArray :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- Change only the independently sampled nonce of a validated request. -/
def AnnexPresentationRequest.atNonce (template : AnnexPresentationRequest) (nonce : AnnexVerifierNonce) :
    AnnexPresentationRequest :=
  { template with nonce := nonce.val }

theorem AnnexPresentationRequest.checkWidths_atNonce {template : AnnexPresentationRequest}
    (registered : template.checkWidths = true) (nonce : AnnexVerifierNonce) :
    (template.atNonce nonce).checkWidths = true := by
  unfold checkWidths at registered ⊢
  obtain ⟨bounds, rest⟩ := Bool.and_eq_true_iff.mp registered
  obtain ⟨_, _, retained⟩ := of_decide_eq_true bounds
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨nonce.property.1, nonce.property.2, retained⟩, rest⟩

/-- The nonce is outside the registered request body and context. -/
def AnnexRequestRegistration.atNonce {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
    {template : AnnexPresentationRequest} (registration : AnnexRequestRegistration base template)
    (nonce : AnnexVerifierNonce) : AnnexRequestRegistration base (template.atNonce nonce) :=
  ⟨registration.entry, template.checkWidths_atNonce registration.widths nonce, registration.entryAt,
    registration.deviceId, registration.credential, registration.attributeMatches, registration.params,
    registration.context, registration.pluginIds, registration.disclosureCounts, registration.issuer⟩

/-- The selected BBS words, outer context, issuer and core indices are
    evidence about the same wire presentation at every sampled nonce. -/
def CanonicalSelectedBbsReadback.atNonce {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
    {template : AnnexPresentationRequest} {registration : AnnexRequestRegistration base template}
    {envelope : Octets} {presentation : ByteArray}
    (wire : CanonicalSelectedBbsReadback registration.native envelope presentation)
    (nonce : AnnexVerifierNonce) :
    CanonicalSelectedBbsReadback (registration.atNonce nonce).native envelope presentation where
  presentation := wire.presentation
  credential := wire.credential
  plugin := wire.plugin
  selected := wire.selected
  presentationRead := wire.presentationRead
  credentialAt := wire.credentialAt
  pluginAt := wire.pluginAt
  devicePlugin := wire.devicePlugin
  selectionRead := wire.selectionRead
  context := wire.context
  issuer := wire.issuer
  issuerFrame := wire.issuerFrame
  issuerNonidentity := wire.issuerNonidentity
  header := wire.header
  committed := wire.committed
  disclosures := wire.disclosures
  disclosureCount := wire.disclosureCount
  disclosureMapRead := wire.disclosureMapRead
  disclosed := wire.disclosed
  disclosedWidth := wire.disclosedWidth
  committedWidth := wire.committedWidth
  words := wire.words
  proofFrame := wire.proofFrame
  proofCanonical := wire.proofCanonical
  commitments := wire.commitments
  outer := wire.outer
  envelopeRead := wire.envelopeRead

/-- Reframe only the outer signing message at this sampled nonce. The exact
    original proof, holder nonce, point encodings and response words stay put. -/
noncomputable def CanonicalSelectedEphFrame.atNonce {limbs coreCount L : Nat}
    {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
    {registration : AnnexRequestRegistration base template} {envelope : Octets} {presentation : ByteArray}
    {wire : CanonicalSelectedBbsReadback registration.native envelope presentation}
    (frame : CanonicalSelectedEphFrame wire) (nonce : AnnexVerifierNonce) :
    CanonicalSelectedEphFrame (wire.atNonce nonce) := by
  have width : (octets nonce.val).length < 256 ^ 4 := by
    simpa [octets, ByteArray.size_data] using lt_of_le_of_lt nonce.property.2 (by decide : 64 < 256 ^ 4)
  have read := frameDeviceMessage_rebindNonce frame.messageFrame (octets nonce.val) width
  exact {
    proof := frame.proof
    fits := frame.fits
    proofFrame := frame.proofFrame
    message := Classical.choose read
    messageFrame := Classical.choose_spec read
    schemaWidth := frame.schemaWidth
    tom := frame.tom
    tomFrame := frame.tomFrame
    points := frame.points
    pointFrame := frame.pointFrame }

/-- Unindexed bytes carried in the original run. -/
structure BbsEphRawPresentation where
  envelope : Octets
  presentation : ByteArray

/-- One output type across all admitted nonce values. The proof-irrelevant
    condition puts a raw presentation in the canonical decoding domain at
    the fixed registration template. It asks for no challenge or proof
    verification result. -/
abbrev NonceFamilyRawOutput {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
    {template : AnnexPresentationRequest} (registration : AnnexRequestRegistration base template) :=
  { raw : BbsEphRawPresentation //
    Nonempty (Σ wire : CanonicalSelectedBbsReadback registration.native raw.envelope raw.presentation,
      CanonicalSelectedEphFrame wire) }

/-- The fixed BBS domain answer depends on the configured issuer and
    credential header, not on the presentation nonce. -/
structure NonceFamilyBbsPreparation {limbs coreCount L : Nat} (base : BbsEphRequest limbs coreCount L) where
  domain : BLSScalar
  generators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
    (fun p => p != 0 && p != base.generators.P1)) = true ∧
    (base.generators.Q1 :: List.ofFn base.generators.H).Nodup
  domainReply : base.hashToScalar bbsDomainDst
    (bbsDomainPayload base.scope.issuerKey (frameCredentialHeader L base.scope.issuerSchema) base.generators) =
      some domain

/-- Re-read the same raw presentation in the actual registered reader at
    any admitted nonce. No inhabited fallback or proof acceptance is needed. -/
theorem nonceFamily_readAt_exists {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
    {template : AnnexPresentationRequest} (registration : AnnexRequestRegistration base template)
    (preparation : NonceFamilyBbsPreparation base) (nonce : AnnexVerifierNonce)
    (raw : NonceFamilyRawOutput registration) :
    ∃ o : BbsEphOutput (registration.atNonce nonce).native,
      readRegisteredBbsEphOutput base (template.atNonce nonce) raw.val.envelope raw.val.presentation =
        some ⟨registration.atNonce nonce, o⟩ ∧
      o.envelope = raw.val.envelope ∧ o.presentation = raw.val.presentation := by
  obtain ⟨wire, frame⟩ := Classical.choice raw.property
  let rebound := wire.atNonce nonce
  have hDomain : base.hashToScalar bbsDomainDst
      (bbsDomainPayload rebound.selected.credential.issuerPk rebound.selected.credential.header base.generators) =
        some preparation.domain := by
    rw [rebound.issuer, rebound.header]
    exact preparation.domainReply
  obtain ⟨o, hRead, hEnvelope, hPresentation, _⟩ :=
    readRegisteredBbsEphOutput_of_pointFrames (registration.atNonce nonce) rebound (frame.atNonce nonce)
      preparation.domain preparation.generators hDomain
  exact ⟨o, hRead, hEnvelope, hPresentation⟩

noncomputable def nonceFamily_readAt {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
    {template : AnnexPresentationRequest} (registration : AnnexRequestRegistration base template)
    (preparation : NonceFamilyBbsPreparation base) (nonce : AnnexVerifierNonce)
    (raw : NonceFamilyRawOutput registration) : BbsEphOutput (registration.atNonce nonce).native :=
  Classical.choose (nonceFamily_readAt_exists registration preparation nonce raw)

theorem nonceFamily_readAt_exact {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
    {template : AnnexPresentationRequest} (registration : AnnexRequestRegistration base template)
    (preparation : NonceFamilyBbsPreparation base) (nonce : AnnexVerifierNonce)
    (raw : NonceFamilyRawOutput registration) :
    let o := nonceFamily_readAt registration preparation nonce raw
    readRegisteredBbsEphOutput base (template.atNonce nonce) raw.val.envelope raw.val.presentation =
      some ⟨registration.atNonce nonce, o⟩ ∧
      o.envelope = raw.val.envelope ∧ o.presentation = raw.val.presentation :=
  Classical.choose_spec (nonceFamily_readAt_exists registration preparation nonce raw)

/-- The nonce-local reader derives the exact signing address and reads
    back the nonce represented by the same sampled bytes. -/
theorem nonceFamily_readAt_signingFrame {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
    {template : AnnexPresentationRequest} (registration : AnnexRequestRegistration base template)
    (preparation : NonceFamilyBbsPreparation base) (nonce : AnnexVerifierNonce)
    (raw : NonceFamilyRawOutput registration) :
    let r := (registration.atNonce nonce).native
    let o := nonceFamily_readAt registration preparation nonce raw
    (DeviceCanonicalCodecs.Stmt.decoded r.codec o.retained.retained.2.statement).nonce = nonce.val ∧
    ∃ statement holderNonce, (signingTarget (bbsEphDevicePort r) o).message =
      annexSigningMessageAddress statement nonce.val holderNonce ∧
      16 ≤ nonce.val.size ∧ 32 ≤ holderNonce.size :=
  (registeredBbsEph_signingFrame (nonceFamily_readAt_exact registration preparation nonce raw).1 rfl).2

end DeviceBinding.AcceptedTranscript
