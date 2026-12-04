-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.NonceFamilyOriginalScore

namespace DeviceBinding

open OracleComp Socket CanonicalFourSlot

variable {G1 Tom Raw Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} {pg : PedGens G1}

namespace CanonicalFourSlot

/-- Totalize the fields of the dependent verifier with a genuinely retained
    output. The original reader's failure is a separate rejecting guard. -/
def PreNonceVerifier.onRawOrReject (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (read : Raw → Option Out) (fallback : Out) :
    PreNonceVerifier G1 Tom Raw limbs coreCount L cfg I pg :=
  let pulled := v.onRaw (fun raw => (read raw).getD fallback)
  { pulled with ok := fun raw => (read raw).isSome && pulled.ok raw }

omit [AddCommGroup Tom] [Module TomScalar Tom] in
def ParsedBindingTail.onRawOrReject {v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg}
    (parsed : ParsedBindingTail pg v) (read : Raw → Option Out) (fallback : Out) :
    ParsedBindingTail pg (v.onRawOrReject read fallback) where
  tail raw := parsed.tail ((read raw).getD fallback)
  sameBytes raw := parsed.sameBytes ((read raw).getD fallback)

/-- Score the actual partial read before consuming the replies. The rejected
    branch has no dependency on a decoded statement, replies or signing log. -/
noncomputable def readOrRejectScore (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (read : Raw → Option Out) (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (trace : InnerDigestNative.Trace Raw limbs cfg.reps) : Bool :=
  match read trace.1.1.output with
  | none => false
  | some output =>
    innerScore (profile := profile) pg GT HT v valid k schemaWidth nonce (trace.onRead (fun _ => output))

/-- The guarded total verifier and the partial reader give the same full
    score on every raw trace. Only a successful read can use the observer's
    replies and original physical log. -/
theorem innerScore_onRawOrReject (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (read : Raw → Option Out) (fallback : Out) (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (trace : InnerDigestNative.Trace Raw limbs cfg.reps) :
    innerScore (profile := profile) pg GT HT (v.onRawOrReject read fallback) valid k schemaWidth nonce trace =
      readOrRejectScore (profile := profile) v read GT HT valid k schemaWidth nonce trace := by
  let get := fun raw => (read raw).getD fallback
  have guard : innerScore (profile := profile) pg GT HT (v.onRawOrReject read fallback) valid k schemaWidth nonce trace =
      ((read trace.1.1.output).isSome &&
        innerScore (profile := profile) pg GT HT (v.onRaw get) valid k schemaWidth nonce trace) := by
    simp only [innerScore, nativeAccepts, PreNonceVerifier.onRawOrReject, Bool.and_assoc, innerMessage, get]
    rfl
  rw [guard, innerScore_onRaw]
  cases h : read trace.1.1.output with
  | none => simp [readOrRejectScore, h]
  | some output =>
    have sameTrace : trace.onRead get = trace.onRead (fun _ => output) := by
      simp only [InnerDigestNative.Trace.onRead, InnerDigestNative.Observation.onRead, get, h, Option.getD_some]
    simp only [h, Option.isSome_some, Bool.true_and, readOrRejectScore, sameTrace]

/-- The equality applies on any common original-run law. It preserves the
    enrolled argument's full score direction and requires no accepted-only
    support restriction. -/
theorem readOrRejectScore_event_eq {Trace : Type} (run : ProbComp Trace)
    (trace : Trace → InnerDigestNative.Trace Raw limbs cfg.reps)
    (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (read : Raw → Option Out) (fallback : Out) (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) :
    Pr{let t ← run}[readOrRejectScore (profile := profile) v read GT HT valid k schemaWidth nonce (trace t) = true] =
    Pr{let t ← run}[innerScore (profile := profile) pg GT HT (v.onRawOrReject read fallback)
      valid k schemaWidth nonce (trace t) = true] := by
  simp only [innerScore_onRawOrReject]

end CanonicalFourSlot

namespace AcceptedTranscript

/-- The nonce-local reader on unrestricted raw presentation and envelope
    bytes. The fixed validated registration supplies the actual request. -/
def nonceFamily_readRaw {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
    {template : AnnexPresentationRequest} (registration : AnnexRequestRegistration base template)
    (nonce : AnnexVerifierNonce) (raw : BbsEphRawPresentation) :
    Option (BbsEphOutput (registration.atNonce nonce).native) :=
  readBbsEphOutput (registration.atNonce nonce).native raw.envelope raw.presentation

theorem nonceFamily_readRaw_registered {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
    {template : AnnexPresentationRequest} (registration : AnnexRequestRegistration base template)
    (nonce : AnnexVerifierNonce) (raw : BbsEphRawPresentation) :
    readRegisteredBbsEphOutput base (template.atNonce nonce) raw.envelope raw.presentation =
      (nonceFamily_readRaw registration nonce raw).map (fun o => ⟨registration.atNonce nonce, o⟩) := by
  cases h : readBbsEphOutput (registration.atNonce nonce).native raw.envelope raw.presentation <;>
    simp [readRegisteredBbsEphOutput, (registration.atNonce nonce).read, nonceFamily_readRaw, h]

theorem nonceFamily_readRaw_success {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
    {template : AnnexPresentationRequest} (registration : AnnexRequestRegistration base template)
    (preparation : NonceFamilyBbsPreparation base) (nonce : AnnexVerifierNonce)
    (raw : NonceFamilyRawOutput registration) :
    nonceFamily_readRaw registration nonce raw.val = some (nonceFamily_readAt registration preparation nonce raw) := by
  have h := (nonceFamily_readAt_exact registration preparation nonce raw).1
  rw [nonceFamily_readRaw_registered registration nonce raw.val] at h
  cases hRead : nonceFamily_readRaw registration nonce raw.val with
  | none => simp [hRead] at h
  | some out =>
    simp only [hRead, Option.map_some, Option.some.injEq, Sigma.mk.inj_iff] at h
    exact congrArg some (eq_of_heq h.2)

end AcceptedTranscript
end DeviceBinding
