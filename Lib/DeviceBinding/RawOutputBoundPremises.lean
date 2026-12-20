-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RawOutputRejection
import DeviceBinding.AcceptedDigestAuthentication
import DeviceBinding.SharedShaXmd

namespace DeviceBinding

set_option maxHeartbeats 1500000

open OracleComp Socket CanonicalFourSlot

namespace CanonicalFourSlot

variable {G1 Tom Raw : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} {pg : PedGens G1}

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem PreNonceVerifier.onRawOrReject_ok {Out : Type}
    (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg) (read : Raw → Option Out) (fallback : Out)
    (raw : Raw) (ok : (v.onRawOrReject read fallback).ok raw = true) :
    (v.onRaw (fun x => (read x).getD fallback)).ok raw = true :=
  (Bool.and_eq_true_iff.mp ok).2

/-- Preserve the full event when the same original run draws a nonce and
    issuer key before producing the raw observer trace. -/
theorem readOrRejectScore_family_event_eq {Nonce T : Type} {Out : Nonce → Type}
    (run : ProbComp T) (nonce : T → Nonce) (issuerKey : T → I.K)
    (trace : T → InnerDigestNative.Trace Raw limbs cfg.reps)
    (verifier : (n : Nonce) → PreNonceVerifier G1 Tom (Out n) limbs coreCount L cfg I pg)
    (read : (n : Nonce) → Raw → Option (Out n)) (fallback : (n : Nonce) → Out n)
    (encodeNonce : Nonce → ByteArray) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) :
    Pr{let t ← run}[readOrRejectScore (profile := profile) (verifier (nonce t)) (read (nonce t))
      GT HT valid (issuerKey t) schemaWidth (encodeNonce (nonce t)) (trace t) = true] =
    Pr{let t ← run}[innerScore (profile := profile) pg GT HT
      ((verifier (nonce t)).onRawOrReject (read (nonce t)) (fallback (nonce t)))
      valid (issuerKey t) schemaWidth (encodeNonce (nonce t)) (trace t) = true] := by
  simp only [innerScore_onRawOrReject]

end CanonicalFourSlot

namespace AcceptedTranscript

/-- The selected BBS challenge as a typed scalar. Its expansion is evaluated
    with the same concrete SHA table and the actual slot-zero DST and payload. -/
def bbsChallengeReplyAt (sha : ByteArray → BindingDigest) (payload : Octets) : BLSScalar :=
  (SharedShaXmd.toFieldWord (SharedShaXmd.fixedExpand sha (bytes payload) (bytes bbsChallengeDst))).val

theorem bbsChallengeReplyAt_val (sha : ByteArray → BindingDigest) (payload : Octets) :
    (bbsChallengeReplyAt sha payload).val =
      bbsScalarView (SharedShaXmd.toFieldWord (SharedShaXmd.fixedExpand sha (bytes payload) (bytes bbsChallengeDst))) := by
  rw [bbsChallengeReplyAt, ZMod.val_natCast]
  rfl

/-- The registered attribute and canonical parameters determine the
    enrollment width and the bounded indexed public-oracle address space. -/
theorem nonceFamily_enrollmentConfig {limbs coreCount L : Nat}
    (base : BbsEphRequest limbs coreCount L) (profile : Profile) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer) :
    DeviceRegistrationMatches base.layout.deviceAttribute.bits limbs base.layout.params profile base.transfer ∧
      limbs * base.transfer.reps ≤ 65536 := by
  have scope := base.layout.deviceRegistration profile base.transfer valid bitsMatch paramsMatch
  refine ⟨scope, ?_⟩
  have limbLimit : limbs ≤ 8 := by
    rcases scope.2.1 with h | h | h
    · rw [scope.2.2.1, h]
    · rw [scope.2.2.1, h]
      decide
    · rw [scope.2.2.1, h]
      decide
  exact (Nat.mul_le_mul limbLimit valid.repsMax).trans (by decide)

section Concrete

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable (registration : AnnexRequestRegistration base template) (nonce : AnnexVerifierNonce)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {I : Issuer BLSScalar BlsG1 L} (issuer : I.PK)
variable (honestKey : ∀ k, issuer = I.pk k → base.issuer = I.sk k • bp2)
variable (nondegenerate : ∀ point : BlsG1, pairing point bp2 = 0 → point = 0)
variable (otherScalar : Fin 2 → ScalarVerifierPort (BbsEphOutput (registration.atNonce nonce).native))
variable (otherPlugins : (i : Fin 2) → ScalarPluginPort (otherScalar i) base.pedersen)
variable (outsideChecks : BbsEphOutput (registration.atNonce nonce).native → Bool)
variable (fallback : BbsEphOutput (registration.atNonce nonce).native)

local notation "reg" => registration.atNonce nonce
local notation "request" => AnnexRequestRegistration.native (registration.atNonce nonce)
local notation "readRaw" => nonceFamily_readRaw registration nonce
local notation "V" => bbsEphPreNonceVerifier request pairing bp2 otherScalar issuer honestKey
  nondegenerate otherPlugins outsideChecks
local notation "Vr" => PreNonceVerifier.onRawOrReject (V) readRaw fallback
local notation "getRaw" => fun x => Option.getD (readRaw x) fallback

/-- The unrestricted output type leaves the accepted geometry unchanged.
    Issuance uses the registered signed indexes directly. The configured
    domain hash at the selected issuer and schema fixes the model domain. -/
theorem rawBoundReaderPremises (k : I.K)
    (domain : base.hashToScalar bbsDomainDst
      (bbsDomainPayload base.scope.issuerKey (frameCredentialHeader L base.scope.issuerSchema) base.generators) =
      some (I.dom issuer)) :
    (Vr).core.sg = base.generators ∧
    (∀ raw, (Vr).ok raw = true →
      (Vr).core.domain (((Vr).scalar 0).statement raw) = I.dom ((Vr).core.pk (((Vr).scalar 0).statement raw))) ∧
    (∀ raw, (Vr).ok raw = true →
      (Vr).core.commitments (((Vr).scalar 0).statement raw) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded (Vr).codec ((Vr).device.statement raw)).coreCommitments) ∧
    (∀ raw, (Vr).ok raw = true → (Vr).core.pk (((Vr).scalar 0).statement raw) = I.pk k →
      ∃ len : ((Vr).core.committedIndexes (((Vr).scalar 0).statement raw)).length = coreCount,
        ∀ j, ((Vr).core.committedIndexes (((Vr).scalar 0).statement raw))[((Vr).codec.request.corePosition j).val]'
          (by simpa only [len] using ((Vr).codec.request.corePosition j).isLt) =
            base.layout.layout.limbsSignedIndex j) := by
  obtain ⟨domOK, coreDecoded, positions⟩ :=
    registeredBbsEph_originalReaderPremises (reg) pairing bp2 otherScalar issuer honestKey nondegenerate
      otherPlugins outsideChecks k base.layout.layout.limbsSignedIndex domain rfl
  have checked := (V).onRawOrReject_ok readRaw fallback
  exact ⟨rfl, fun raw ok => domOK (getRaw raw) (checked raw ok),
    fun raw ok => coreDecoded (getRaw raw) (checked raw ok),
    fun raw ok => positions (getRaw raw) (checked raw ok)⟩

/-- A positive full score reads the exact raw output. It fixes the slot-zero
    oracle address, the sampled nonce and the actual signing frame before
    any comparison to a concrete BBS scalar response. -/
theorem rawBoundScore_readback (valid : base.transfer.Valid) (k : I.K) (schemaWidth : Nat)
    (obs : InnerDigestNative.Observation BbsEphRawPresentation limbs base.transfer.reps)
    (log : Signing.Log P256Scalar ByteArray)
    (full : innerScore (profile := profile) base.pedersen tomGT tomHT (Vr) valid k schemaWidth nonce.val
      ((obs, (fun _ => none, fun _ => none)), (0, log)) = true) :
    ∃ o : BbsEphOutput request,
      readRegisteredBbsEphOutput base (template.atNonce nonce) obs.output.envelope obs.output.presentation =
        some ⟨reg, o⟩ ∧
      keys (Vr).codec (Vr).scalar (Vr).device 0 obs.output = .inl (bytes bbsChallengeDst, bytes o.bbs.challengePayload) ∧
      obs.scalars 0 = o.bbs.proof.c.val ∧
      (DeviceCanonicalCodecs.Stmt.decoded (Vr).codec ((Vr).device.statement obs.output)).nonce = nonce.val ∧
      ∃ statement holderNonce, innerMessage base.pedersen (Vr) obs.output =
        annexSigningMessageAddress statement nonce.val holderNonce ∧
        16 ≤ nonce.val.size ∧ 32 ≤ holderNonce.size := by
  cases h : readRaw obs.output with
  | none =>
    have scored :=  (innerScore_onRawOrReject (profile := profile) (V) readRaw fallback tomGT tomHT valid k
      schemaWidth nonce.val ((obs, (fun _ => none, fun _ => none)), (0, log))) ▸ full
    simp [readOrRejectScore, h] at scored
  | some o =>
    have actualRead : readRegisteredBbsEphOutput base (template.atNonce nonce) obs.output.envelope
        obs.output.presentation = some ⟨reg, o⟩ := by
      rw [nonceFamily_readRaw_registered registration nonce obs.output, h]
      rfl
    have mappedRead : getRaw obs.output = o := by simp [h]
    have hKeys := (bbsEphPreNonceVerifier_keys request pairing bp2 otherScalar issuer honestKey nondegenerate
      otherPlugins outsideChecks o).1
    have hFrame := (registeredBbsEph_signingFrame actualRead rfl).2
    refine ⟨o, actualRead, ?_, ?_, ?_⟩
    · change keys ((V).onRaw getRaw).codec ((V).onRaw getRaw).scalar ((V).onRaw getRaw).device 0 obs.output = _
      rw [nativeKeys_onRaw]
      simp only [h, Option.getD_some]
      exact hKeys
    · unfold innerScore nativeAccepts at full
      have allChecks := (Bool.and_eq_true_iff.mp full).2
      have slot := (List.all_eq_true.mp allChecks) 0 (by simp)
      change ((V).scalar 0).fs.accepts (((V).scalar 0).statement (getRaw obs.output))
        (((V).scalar 0).proof (getRaw obs.output)) (obs.scalars 0) = true at slot
      rw [mappedRead] at slot
      change (_ && decide (o.bbs.proof.c.val = obs.scalars 0)) = true at slot
      exact (of_decide_eq_true (Bool.and_eq_true_iff.mp slot).2).symm
    · change (DeviceCanonicalCodecs.Stmt.decoded (V).codec ((V).device.statement (getRaw obs.output))).nonce =
        nonce.val ∧ ∃ statement holderNonce, innerMessage base.pedersen (V) (getRaw obs.output) =
          annexSigningMessageAddress statement nonce.val holderNonce ∧
          16 ≤ nonce.val.size ∧ 32 ≤ holderNonce.size
      rwa [mappedRead]

end Concrete
end AcceptedTranscript
end DeviceBinding
