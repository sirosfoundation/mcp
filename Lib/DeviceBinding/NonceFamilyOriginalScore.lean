-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.NonceFamilyObserver

namespace DeviceBinding.AcceptedTranscript

open Socket CanonicalFourSlot

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable (registration : AnnexRequestRegistration base template)
variable (preparation : NonceFamilyBbsPreparation base) (nonce : AnnexVerifierNonce)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {I : Issuer BLSScalar BlsG1 L} (issuer : I.PK)
variable (honestKey : ∀ k, issuer = I.pk k → base.issuer = I.sk k • bp2)
variable (nondegenerate : ∀ point : BlsG1, pairing point bp2 = 0 → point = 0)

local notation "reg" => registration.atNonce nonce
local notation "request" => AnnexRequestRegistration.native (registration.atNonce nonce)
local notation "reader" => nonceFamily_readAt registration preparation nonce
local notation "Raw" => NonceFamilyRawOutput registration

variable (otherScalar : Fin 2 → ScalarVerifierPort (BbsEphOutput (registration.atNonce nonce).native))
variable (otherPlugins : (i : Fin 2) → ScalarPluginPort (otherScalar i) base.pedersen)
variable (outsideChecks : BbsEphOutput (registration.atNonce nonce).native → Bool)

local notation "V" => bbsEphPreNonceVerifier request pairing bp2 otherScalar issuer honestKey
  nondegenerate otherPlugins outsideChecks
local notation "Vr" => PreNonceVerifier.onRaw (V) reader

/-- All nonce-local verifiers share the configured BBS generators. The
    remaining issuer and issuance conditions refer to fixed values. -/
theorem nonceFamily_rawReaderPremises (k : I.K) (signedIndex : Fin limbs → Fin L)
    (domain : preparation.domain = I.dom issuer)
    (index : base.layout.layout.limbsSignedIndex = signedIndex) :
    (Vr).core.sg = base.generators ∧
    (∀ raw, (Vr).ok raw = true →
      (Vr).core.domain (((Vr).scalar 0).statement raw) = I.dom ((Vr).core.pk (((Vr).scalar 0).statement raw))) ∧
    (∀ raw, (Vr).ok raw = true →
      (Vr).core.commitments (((Vr).scalar 0).statement raw) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded (Vr).codec ((Vr).device.statement raw)).coreCommitments) ∧
    (∀ (raw : Raw), (Vr).ok raw = true → (Vr).core.pk (((Vr).scalar 0).statement raw) = I.pk k →
      ∃ len : ((Vr).core.committedIndexes (((Vr).scalar 0).statement raw)).length = coreCount,
        ∀ j, ((Vr).core.committedIndexes (((Vr).scalar 0).statement raw))[((Vr).codec.request.corePosition j).val]'
          (by simpa only [len] using ((Vr).codec.request.corePosition j).isLt) = signedIndex j) := by
  obtain ⟨domOK, coreDecoded, positions⟩ :=
    registeredBbsEph_originalReaderPremises (reg) pairing bp2 otherScalar issuer honestKey nondegenerate
      otherPlugins outsideChecks k signedIndex (domain ▸ preparation.domainReply) index
  exact ⟨rfl, fun raw => domOK (reader raw), fun raw => coreDecoded (reader raw), fun raw => positions (reader raw)⟩

private def originalScoreScope (k : I.K) (schemaWidth : Nat) (o : BbsEphOutput request) : Prop :=
  DeviceRegistrationMatches schemaWidth limbs (V).codec.request.params profile base.transfer ∧
    (V).core.pk (((V).scalar 0).statement o) = I.pk k

/-- Project the full original observer score to the executable selected
    checks on the identical raw output, nonce and physical signing log.
    The concrete BBS hash callback must provide the observer's checked
    scalar reply at the selected proof's actual challenge address. -/
theorem nonceFamilyFull_implies_selectedOriginal
    (valid : base.transfer.Valid) (k : I.K) (schemaWidth : Nat)
    (obs : InnerDigestNative.Observation Raw limbs base.transfer.reps)
    (log : Signing.Log P256Scalar ByteArray) (bbsReply : BLSScalar)
    (hashReply : base.hashToScalar bbsChallengeDst (reader obs.output).bbs.challengePayload = some bbsReply)
    (observedReply : obs.scalars 0 = bbsReply.val)
    (full : innerScore (profile := profile) base.pedersen tomGT tomHT (Vr) valid k schemaWidth nonce.val
      ((obs, (fun _ => none, fun _ => none)), (0, log)) = true) :
    let derive := Signing.rawDeviceTupleEquiv profile limbs base.transfer.reps base.transfer.bc
      (valid.challengeMax.trans (by decide))
    registeredSelectedOriginalAccepts base (template.atNonce nonce) obs.output.val.envelope
      obs.output.val.presentation nonce.val log
      (fun _ => originalScoreScope (profile := profile) registration nonce pairing bp2 issuer honestKey nondegenerate
        otherScalar otherPlugins outsideChecks k schemaWidth)
      pairing bp2 (fun _ => InnerDigestSigning.p256Representative obs.inner) (derive (obs.binding, obs.words)).1 = true := by
  dsimp only
  let derive := Signing.rawDeviceTupleEquiv profile limbs base.transfer.reps base.transfer.bc
    (valid.challengeMax.trans (by decide))
  let answer := (derive (obs.binding, obs.words)).1
  let scope := originalScoreScope (profile := profile) registration nonce pairing bp2 issuer honestKey nondegenerate
    otherScalar otherPlugins outsideChecks k schemaWidth
  have fullRead := (registeredScore_onRaw (profile := profile) (V) reader tomGT tomHT valid k schemaWidth
    nonce.val obs log) ▸ full
  have hReplies :
      (Fin.lastCases (.inr answer) (fun i : Fin 3 => .inl (obs.scalars i))) =
        bbsEphReplies request bbsReply (fun i => obs.scalars i.succ) answer := by
    funext i
    fin_cases i
    · exact congrArg Sum.inl observedReply
    · rfl
    · rfl
    · rfl
  let nonceGuard := fun o =>
    (DeviceCanonicalCodecs.Stmt.decoded (V).codec ((V).device.statement o)).nonce = nonce.val ∧
        DeviceRegistrationMatches schemaWidth limbs (V).codec.request.params profile base.transfer ∧
        Signing.MessageFresh log (innerMessage base.pedersen (V) o) ∧
        (V).core.pk (((V).scalar 0).statement o) = I.pk k
  have hGuard : nonceGuard =
      (fun o => scope o ∧
        (DeviceCanonicalCodecs.Stmt.decoded (V).codec ((V).device.statement o)).nonce = nonce.val ∧
        Signing.MessageFresh log (signingTarget (V).device o).message) := by
    funext o
    apply propext
    constructor
    · rintro ⟨hn, hr, hf, hk⟩
      exact ⟨⟨hr, hk⟩, hn, hf⟩
    · rintro ⟨⟨hr, hk⟩, hn, hf⟩
      exact ⟨hn, hr, hf, hk⟩
  have hFull := fullRead
  unfold innerScore at hFull
  change nativeAccepts (profile := profile) (V).codec (V).scalar (V).device p256_order_annihilates
      (fun _ => InnerDigestSigning.p256Representative obs.inner) base.pedersen tomGT tomHT (V).ok
      nonceGuard (reader obs.output) (Fin.lastCases (.inr answer) (fun i : Fin 3 => .inl (obs.scalars i))) = true at hFull
  rw [hGuard, hReplies] at hFull
  exact registeredFull_implies_selectedOriginal (reg) pairing bp2 otherScalar issuer honestKey nondegenerate
    otherPlugins outsideChecks (reader obs.output) log _ answer (fun _ => scope) bbsReply (fun i => obs.scalars i.succ)
    (nonceFamily_readAt_exact registration preparation nonce obs.output).1 hashReply hFull

end DeviceBinding.AcceptedTranscript
