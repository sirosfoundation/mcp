-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RawOutputBoundPremises

namespace DeviceBinding.AcceptedTranscript

set_option maxHeartbeats 1500000

theorem retainConcreteAnnexEPH_rebindOuter {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {oldNonce proof : ByteArray} {outer : EnvelopeReadback}
    {original : ConcreteRetainedEPH cfg request oldNonce outer}
    (read : retainConcreteAnnexEPH cfg request oldNonce outer proof = some original)
    (nonce : AnnexVerifierNonce) (nextOuter : EnvelopeReadback)
    (envWidth : (frameEnvelope nextOuter).length = (frameEnvelope outer).length)
    (sameCore : readCredential request.credentialIndex (frameEnvelope outer) =
      readCredential request.credentialIndex (frameEnvelope nextOuter))
    (sameIssuer : (readSelectedCredential request.credentialIndex (frameEnvelope nextOuter) >>=
      fun entry => readBlsIssuerKey (bytes entry.credential.issuerPk)) =
      (readSelectedCredential request.credentialIndex (frameEnvelope outer) >>=
      fun entry => readBlsIssuerKey (bytes entry.credential.issuerPk))) :
    ∃ next, retainConcreteAnnexEPH cfg request nonce.val nextOuter proof = some next ∧
      next.issuer = original.issuer := by
  have width : (octets nonce.val).length < 256 ^ 4 := by
    simpa [octets, ByteArray.size_data] using lt_of_le_of_lt nonce.property.2 (by decide : 64 < 256 ^ 4)
  unfold retainConcreteAnnexEPH at read
  split at read
  · cases read
  next s first resp hEph =>
    split at read
    · cases read
    next issuer hIssuer =>
      cases Option.some.inj read
      obtain ⟨newStmt, newFirst, hNew, oldFields, newFields, hOldFields, hNewFields, hOldEnv, hNewEnv⟩ :=
        retainAnnexEPH_rebindEnvelopeAndNonce hEph nonce.val width nextOuter envWidth sameCore
      have hNewIssuer : readCredentialIssuerKey request.credentialIndex newStmt.val = some issuer := by
        refine Eq.trans ?_ hIssuer
        unfold readCredentialIssuerKey
        rw [hOldFields, hNewFields]
        change (readSelectedCredential request.credentialIndex newFields.env >>= fun selected =>
          readBlsIssuerKey (bytes selected.credential.issuerPk)) =
          (readSelectedCredential request.credentialIndex oldFields.env >>= fun selected =>
            readBlsIssuerKey (bytes selected.credential.issuerPk))
        simpa only [hOldEnv, hNewEnv] using sameIssuer
      let origin := retainAnnexEPH_envelope hNew
      let next : ConcreteRetainedEPH cfg request nonce.val nextOuter :=
        ⟨newStmt, ⟨proof, newFirst, resp, origin.1⟩, issuer, hNewIssuer, origin.2⟩
      refine ⟨next, ?_, rfl⟩
      unfold retainConcreteAnnexEPH
      split
      next hNone => rw [hNew] at hNone; cases hNone
      next s' f' resp' hRead =>
        cases Option.some.inj (hRead.symm.trans hNew)
        split
        next hNone => rw [hNewIssuer] at hNone; cases hNone
        next issuer' hReadIssuer =>
          cases Option.some.inj (hReadIssuer.symm.trans hNewIssuer)
          rfl

private theorem retainConcreteAnnexEPH_rebind {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {oldNonce proof : ByteArray} {outer : EnvelopeReadback}
    {original : ConcreteRetainedEPH cfg request oldNonce outer}
    (read : retainConcreteAnnexEPH cfg request oldNonce outer proof = some original)
    (nonce : AnnexVerifierNonce) :
    ∃ next, retainConcreteAnnexEPH cfg request nonce.val outer proof = some next ∧
      next.issuer = original.issuer :=
  retainConcreteAnnexEPH_rebindOuter read nonce outer rfl rfl rfl

private theorem retainConcreteAnnexEnvelope_rebind {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {oldNonce proof : ByteArray} {envelope : Octets}
    {original : (outer : EnvelopeReadback) × ConcreteRetainedEPH cfg request oldNonce outer}
    (read : retainConcreteAnnexEnvelope cfg request oldNonce envelope proof = some original)
    (nonce : AnnexVerifierNonce) :
    ∃ next, retainConcreteAnnexEnvelope cfg request nonce.val envelope proof = some next ∧
      next.2.issuer = original.2.issuer := by
  obtain ⟨outer, hOuter, rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨proofRead, hProofRead, hSome⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj hSome
  obtain ⟨next, hNext, hIssuer⟩ := retainConcreteAnnexEPH_rebind hProofRead nonce
  exact ⟨⟨outer, next⟩, Option.bind_eq_some_iff.mpr ⟨outer, hOuter,
    Option.bind_eq_some_iff.mpr ⟨next, hNext, rfl⟩⟩, hIssuer⟩

private theorem readBbsEphOutput_inputBytes {limbs coreCount L : Nat} {r : BbsEphRequest limbs coreCount L}
    {envelope : Octets} {presentation : ByteArray} {out : BbsEphOutput r}
    (read : readBbsEphOutput r envelope presentation = some out) :
    out.envelope = envelope ∧ out.presentation = presentation := by
  unfold readBbsEphOutput at read
  split at read
  · cases read
  · split at read
    · cases read
    · split at read
      · cases Option.some.inj read
        exact ⟨rfl, rfl⟩
      · cases read

/-- A successful native read at one admitted nonce gives a successful read of
    the same raw presentation at every admitted nonce. Only the framing of
    the public nonce changes. -/
theorem nonceFamily_readRaw_rebind {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
    {template : AnnexPresentationRequest} (registration : AnnexRequestRegistration base template)
    {oldNonce : AnnexVerifierNonce} (nonce : AnnexVerifierNonce) {raw : BbsEphRawPresentation}
    {out : BbsEphOutput (registration.atNonce oldNonce).native}
    (read : nonceFamily_readRaw registration oldNonce raw = some out) :
    ∃ next, nonceFamily_readRaw registration nonce raw = some next := by
  let original := out.retained
  obtain ⟨env, hEnv, issuerEnv⟩ := retainConcreteAnnexEnvelope_rebind original.retentionRead nonce
  let retained : RetainedPresentationEPH base.transfer base.layout nonce.val base.scope base.disclosures
      out.envelope out.presentation :=
    ⟨original.presentation, original.credential, original.plugin, original.selected, env,
      original.presentationRead, original.credentialAt, original.pluginAt, original.devicePlugin, original.selectionRead,
      original.credentialMatch, hEnv⟩
  obtain ⟨words, hWords, oldIssuer, _, _, _, _, _, _, _, _, hDomain⟩ := readBbsVerifierInput_original out.bbsRead
  have hGenerators : ¬ (!( (base.generators.Q1 :: List.ofFn base.generators.H).all
      (fun pt => pt != 0 && pt != base.generators.P1)) ∨
      ¬ (base.generators.Q1 :: List.ofFn base.generators.H).Nodup) := by
    intro bad
    have readBbs := out.bbsRead
    unfold readBbsVerifierInput at readBbs
    dsimp only at readBbs
    split at readBbs
    · cases readBbs
    next good => exact good bad
  have hBbs : ∃ next, readBbsVerifierInput retained base.generators base.pedersen base.hashToScalar = some next := by
    unfold readBbsVerifierInput
    dsimp only
    split
    next bad => exact (hGenerators bad).elim
    · exact ⟨_, Option.bind_eq_some_iff.mpr ⟨words, hWords,
        Option.bind_eq_some_iff.mpr ⟨out.bbs.statement.domain, hDomain, rfl⟩⟩⟩
  obtain ⟨nextBbs, hNextBbs⟩ := hBbs
  obtain ⟨_, _, hNextIssuer, _⟩ := readBbsVerifierInput_original hNextBbs
  have configured : original.retained.2.issuer = base.issuer := oldIssuer.symm.trans out.issuer
  have reboundIssuer : nextBbs.issuer = base.issuer := hNextIssuer.trans (issuerEnv.trans configured)
  let next : BbsEphOutput (registration.atNonce nonce).native :=
    ⟨out.envelope, out.presentation, retained, nextBbs, retained.read, hNextBbs, reboundIssuer⟩
  have inputs := readBbsEphOutput_inputBytes read
  refine ⟨next, ?_⟩
  unfold nonceFamily_readRaw
  rw [← inputs.1, ← inputs.2]
  exact next.read

/-- A genuine witness for the total dependent fields exists at every admitted
    nonce as soon as the real reader has any successful output. -/
noncomputable def nonceFamily_fallbackOfRead {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
    {template : AnnexPresentationRequest} (registration : AnnexRequestRegistration base template)
    (existsRead : ∃ n : AnnexVerifierNonce, Nonempty (BbsEphOutput (registration.atNonce n).native))
    (nonce : AnnexVerifierNonce) : BbsEphOutput (registration.atNonce nonce).native := by
  let n := Classical.choose existsRead
  let out := Classical.choice (Classical.choose_spec existsRead)
  let raw : BbsEphRawPresentation := ⟨out.envelope, out.presentation⟩
  exact (nonceFamily_readRaw_rebind registration nonce (raw := raw) (oldNonce := n) out.read).choose

/-- The empty reader domain gives a rejection for every raw output and
    every admitted nonce, without selecting a dependent-field fallback. -/
theorem nonceFamily_readRaw_none_of_noRead {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
    {template : AnnexPresentationRequest} (registration : AnnexRequestRegistration base template)
    (noRead : ¬ ∃ n : AnnexVerifierNonce, Nonempty (BbsEphOutput (registration.atNonce n).native))
    (nonce : AnnexVerifierNonce) (raw : BbsEphRawPresentation) :
    nonceFamily_readRaw registration nonce raw = none := by
  cases nonceFamily_readRaw registration nonce raw with
  | none => rfl
  | some out => exact (noRead ⟨nonce, ⟨out⟩⟩).elim

end DeviceBinding.AcceptedTranscript
