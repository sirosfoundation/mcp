-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RawOutputReaderDomain
import DeviceBinding.RegisteredSchemaRequest

namespace DeviceBinding.AcceptedTranscript

private theorem retainedInnerRead {limbs n L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs n L} {nonce proof : ByteArray} {env : Octets}
    {output : (o : EnvelopeReadback) × ConcreteRetainedEPH cfg request nonce o}
    (read : retainConcreteAnnexEnvelope cfg request nonce env proof = some output) :
    retainConcreteAnnexEPH cfg request nonce output.1 proof = some output.2 := by
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, inner, assembled⟩ := Option.bind_eq_some_iff.mp read
  cases Option.some.inj assembled
  exact inner

private theorem retainedEnvWidth {limbs n L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs n L} {nonce proof : ByteArray} {outer : EnvelopeReadback}
    {output : ConcreteRetainedEPH cfg request nonce outer}
    (read : retainConcreteAnnexEPH cfg request nonce outer proof = some output) :
    (frameEnvelope outer).length < 256 ^ 4 := by
  unfold retainConcreteAnnexEPH at read
  split at read
  · cases read
  next s first resp h =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, framed, _⟩ := Option.bind_eq_some_iff.mp rest
    exact frameDeviceMessage_env_bound framed

/-- A parser witness for one registered request is sufficient at another
    equal-width context. Only the envelope and signing message are reframed.
    The actual BCDP, BBS and EPH proof bytes are reused. -/
theorem BbsEphOutput.rebindContext {limbs n L : Nat} {r : BbsEphRequest limbs n L}
    (out : BbsEphOutput r) (ctx : Octets) (width : ctx.length = r.scope.context.length)
    (nonce : AnnexVerifierNonce) :
    ∃ next : BbsEphOutput { r with scope := {r.scope with context := ctx}, nonce := nonce.val },
      next.presentation = out.presentation := by
  let original := out.retained
  let outer := original.retained.1
  let nextOuter := { outer with context := ctx }
  let env := frameEnvelope nextOuter
  let sel := { original.selected with context := ctx }
  have ho : readEnvelope out.envelope = some outer := (retainConcreteAnnexEnvelope_original original.retentionRead).1
  obtain ⟨old, entry, read, hctx, atIndex, fields⟩ := readSelectedCredential_origin original.selectionRead
  have eqOuter : old = outer := Option.some.inj (read.symm.trans ho)
  subst old
  have sourceContext : outer.context = r.scope.context := hctx.trans original.credentialMatch.context
  have contextWidth : ctx.length = outer.context.length := width.trans (congrArg List.length sourceContext).symm
  have oldInner := retainedInnerRead original.retentionRead
  have widthBound : ctx.length < 256 ^ 4 := by
    rw [contextWidth]
    exact lt_of_le_of_lt (frameEnvelope_context_le _) (retainedEnvWidth oldInner)
  have nextRead : readEnvelope env = some nextOuter := readEnvelope_rebindContext ho ctx widthBound
  have nextSelect : readSelectedCredential r.layout.credentialIndex env = some sel := by
    unfold readSelectedCredential
    exact Option.bind_eq_some_iff.mpr ⟨nextOuter, nextRead, Option.bind_eq_some_iff.mpr
      ⟨entry, atIndex, Option.bind_eq_some_iff.mpr ⟨original.selected.credential, fields, rfl⟩⟩⟩
  have oldSelect : readSelectedCredential r.layout.credentialIndex (frameEnvelope outer) = some original.selected := by
    rw [readEnvelope_reframe ho]
    exact original.selectionRead
  have sameCore : readCredential r.layout.credentialIndex (frameEnvelope outer) =
      readCredential r.layout.credentialIndex env := by
    simp [readCredential, oldSelect, nextSelect, sel]
  have sameIssuer : (readSelectedCredential r.layout.credentialIndex env >>= fun c => readBlsIssuerKey (bytes c.credential.issuerPk)) =
      (readSelectedCredential r.layout.credentialIndex (frameEnvelope outer) >>= fun c => readBlsIssuerKey (bytes c.credential.issuerPk)) := by
    rw [nextSelect, oldSelect]
    rfl
  obtain ⟨inner, hInner, issuer⟩ := retainConcreteAnnexEPH_rebindOuter oldInner nonce nextOuter
    (frameEnvelope_context_width outer ctx contextWidth) sameCore sameIssuer
  let newScope := {r.scope with context := ctx}
  let source := original.credentialMatch
  let matched : PresentationCredentialMatch r.layout newScope r.disclosures original.credential sel :=
    ⟨source.disclosures, rfl, source.issuer, source.header, source.committed, source.disclosureCount,
      source.disclosureMapRead, source.disclosed, source.commitments⟩
  let kept : RetainedPresentationEPH r.transfer r.layout nonce.val newScope r.disclosures env out.presentation :=
    ⟨original.presentation, original.credential, original.plugin, sel, ⟨nextOuter, inner⟩,
      original.presentationRead, original.credentialAt, original.pluginAt, original.devicePlugin, nextSelect, matched,
      Option.bind_eq_some_iff.mpr ⟨nextOuter, nextRead, Option.bind_eq_some_iff.mpr ⟨inner, hInner, rfl⟩⟩⟩
  obtain ⟨words, hWords, oldIssuer, _, _, _, _, _, _, _, _, hDomain⟩ := readBbsVerifierInput_original out.bbsRead
  have readBbs := out.bbsRead
  unfold readBbsVerifierInput at readBbs
  dsimp only at readBbs
  split at readBbs
  · cases readBbs
  next good =>
    have h : ∃ b, readBbsVerifierInput kept r.generators r.pedersen r.hashToScalar = some b := by
      unfold readBbsVerifierInput
      dsimp only
      rw [ite_eq_right good]
      exact ⟨_, Option.bind_eq_some_iff.mpr ⟨words, hWords,
        Option.bind_eq_some_iff.mpr ⟨out.bbs.statement.domain, hDomain, rfl⟩⟩⟩
    obtain ⟨b, hb⟩ := h
    obtain ⟨_, _, hi, _⟩ := readBbsVerifierInput_original hb
    exact ⟨⟨env, out.presentation, kept, b, kept.read, hb,
      hi.trans (issuer.trans (oldIssuer.symm.trans out.issuer))⟩, rfl⟩

end DeviceBinding.AcceptedTranscript
