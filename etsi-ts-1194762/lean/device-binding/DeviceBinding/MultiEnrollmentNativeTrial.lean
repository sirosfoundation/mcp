-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PresentationMultiEnrollment
import DeviceBinding.PreNonceAuthentication
import DeviceBinding.CanonicalKeyAverage
import DeviceBinding.SigningLoggedTargetAuthentication

/-! # Native multiple-enrollment verification, extraction, and signing reduction

The original native verifier checks the challenged selector, the configured
issuer key and domain, the request nonce, and message freshness in the
original pass. The capped signing reduction uses the same original checks
before it selects a target. Every signature forwarded in any pass is recorded
in the single external P-256 signing history.
-/

namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec ENNReal Rewinding Star Socket

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {Id G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (messageHash : ByteArray → P256Scalar) (GT HT : Tom)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
variable (registry : PresentationEnrollmentRegistry Id L cfg.bx limbs) (target : Id)
variable (P : PreNonceProver profile limbs cfg.reps cfg.bc Out)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Log" => Signing.Log P256Scalar ByteArray
local notation "Output" => Out × (Fin 4 → Answer)
local notation "LoggedOutput" => Output × Log
local notation "ReplayProof" => ReplayProofAt v.codec v.scalar profile
local notation "S" => setting (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok
local notation "X" => socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok v.core v.plugins
local notation "padded" => fun Q => Signing.decorateSignedMixed (keys v.codec v.scalar v.device) (P Q)

/-- The nonce and issuer fields are checked on the original statement. -/
structure MultiEnrollmentNativeScope (k : I.K) (nonceBytes : ByteArray) (o : Out) : Prop where
  nonce : (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).nonce = nonceBytes
  issuer : v.core.pk ((v.scalar 0).statement o) = I.pk k
  domain : v.core.domain ((v.scalar 0).statement o) = I.dom (I.pk k)

/-- The original public scope, selector, and signing history determine eligibility. -/
structure MultiEnrollmentNativeOriginal (k : I.K) (nonceBytes : ByteArray) (base : Out × Log) : Prop where
  scope : MultiEnrollmentNativeScope pg v k nonceBytes base.1
  selected : PresentationEnrollmentSelected v.scalar pg v.core registry target base.1
  fresh : Signing.MessageFresh base.2 (signingTarget v.device base.1).message

/-- The target callback sees the physical original pass and no replay state. -/
noncomputable def multiEnrollmentNativeTarget (k : I.K) (schemaWidth : Nat) (nonceBytes : ByteArray)
    (base : LoggedOutput) : Option (Signing.LateTarget P256Point ByteArray) := by
  classical
  exact if MultiEnrollmentNativeScope pg v k nonceBytes base.1.1 then
    presentationMultiEnrollmentTarget v.device v.scalar pg v.core registry target schemaWidth base else none

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Exactly the original successful scope and selector check enables the
capped signing reduction's message and nonce point. -/
theorem multiEnrollmentNativeTarget_eq_some_iff (k : I.K) (schemaWidth : Nat) (nonceBytes : ByteArray)
    (base : LoggedOutput) (selected : Signing.LateTarget P256Point ByteArray) :
    multiEnrollmentNativeTarget pg v registry target k schemaWidth nonceBytes base = some selected ↔
      DeviceRegistrationMatches schemaWidth limbs v.codec.request.params profile cfg ∧
      MultiEnrollmentNativeOriginal pg v registry target k nonceBytes (base.1.1, base.2) ∧
      presentationRawTarget v.device base = selected := by
  classical
  by_cases h : MultiEnrollmentNativeScope pg v k nonceBytes base.1.1
  · simp only [multiEnrollmentNativeTarget, ite_eq_left h, presentationMultiEnrollmentTarget_eq_some_iff]
    exact ⟨fun ⟨hsel, hreg, heq⟩ => ⟨hreg.1, ⟨h, hsel, hreg.2⟩, heq⟩,
      fun ⟨hreg, horig, heq⟩ => ⟨horig.selected, ⟨hreg, horig.fresh⟩, heq⟩⟩
  · simp only [multiEnrollmentNativeTarget, ite_eq_right h, reduceCtorEq, false_iff]
    exact fun horig => h horig.2.1.scope

/-- Run native presentation once against the live signer, with its exact
original message and public credential checks. -/
noncomputable def multiEnrollmentNativeVerify (secret : P256Scalar) (k : I.K)
    (schemaWidth : Nat) (nonceBytes : ByteArray) : ProbComp Bool :=
  Signing.deviceRun p256XModOrder p256Generator messageHash secret
    (Signing.nativeSignedVerify (keys v.codec v.scalar v.device) (P (secret • p256Generator)) (fun o log =>
      nativeAccepts (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok
        (fun o => DeviceRegistrationMatches schemaWidth limbs v.codec.request.params profile cfg ∧
          MultiEnrollmentNativeOriginal pg v registry target k nonceBytes (o, log)) o))

/-- Run first-accepting extraction with its original pass, actual retained
compatible proof, and count of complete passes. -/
noncomputable def multiEnrollmentNativeExtract (secret : P256Scalar) (q : Nat) :
    ProbComp (Option (LoggedOutput × ReplayProof) × Nat) :=
  Signing.deviceRun p256XModOrder p256Generator messageHash secret
    (Signing.signingExtract S (X).slot (padded (secret • p256Generator)) (q + 4))

/-- A named break on an original selected presentation. The recovered BBS
signature case tests its full signed vector against the actual issuer log. -/
def MultiEnrollmentNativeBad (k : I.K) (schemaWidth : Nat) (nonceBytes : ByteArray)
    (issued : List (RegisteredPresentationIssuance registry)) (base : LoggedOutput) (π : ReplayProof) : Prop :=
  v.ok base.1.1 = true ∧
    DeviceRegistrationMatches schemaWidth limbs v.codec.request.params profile cfg ∧
    MultiEnrollmentNativeOriginal pg v registry target k nonceBytes (base.1.1, base.2) ∧
    AuthenticationBad v.device v.scalar messageHash pg GT HT v.ok v.core v.plugins k
      (issued.map RegisteredPresentationIssuance.record) base.1 π

open Classical in
noncomputable def multiEnrollmentNativeBreak (secret : P256Scalar) (k : I.K) (schemaWidth : Nat)
    (nonceBytes : ByteArray) (issued : List (RegisteredPresentationIssuance registry)) (q : Nat) : ProbComp Bool :=
  (fun z => decide (Signing.loggedPairBreak
    (MultiEnrollmentNativeBad pg messageHash GT HT v registry target k schemaWidth nonceBytes issued) z.1)) <$>
      multiEnrollmentNativeExtract pg messageHash GT HT v P secret q

/-- The named capped reduction uses the same original target and fourth-slot
extractor, with the original pass and at most T additional complete passes. -/
noncomputable def multiEnrollmentNativeSigningAdversary (k : I.K) (schemaWidth : Nat)
    (nonceBytes : ByteArray) (q T : Nat) (fallback : ByteArray) :
    P256Point → OracleComp (Signing.SigningSpec P256Scalar ByteArray) (ByteArray × Signing.Signature P256Scalar) :=
  Signing.lateForgeryReduction
    (Signing.firstAcceptingLiveSigningClient S padded (X).slot (q + 4) T
      (fun _ r => multiEnrollmentNativeTarget pg v registry target k schemaWidth nonceBytes r.out)
      (fun raw => raw.bind (fun o => authenticationRecover (profile := profile)
        v.device v.scalar messageHash pg GT HT v.ok v.core v.plugins o.1.1 o.2))) fallback

noncomputable def multiEnrollmentNativeStrong (secret : P256Scalar) (k : I.K) (schemaWidth : Nat)
    (nonceBytes : ByteArray) (q T : Nat) (fallback : ByteArray) : ProbComp Bool :=
  Signing.strongForgeTrial p256XModOrder p256Generator messageHash
    (multiEnrollmentNativeSigningAdversary pg messageHash GT HT v registry target P k schemaWidth nonceBytes q T fallback)
    secret

/-- The capped adversary charges every signing forward, including the original
pass. The compile-time challenge budget adds four decoration lookups. -/
theorem multiEnrollmentNativeSigningAdversary_budget (k : I.K) (schemaWidth : Nat) (nonceBytes : ByteArray)
    (q T per : Nat) (fallback : ByteArray) (Q : P256Point)
    (hp : IsQueryBoundP (P Q) (fun t => t.isRight = true) per) :
    IsQueryBoundP (multiEnrollmentNativeSigningAdversary pg messageHash GT HT v registry target P
      k schemaWidth nonceBytes q T fallback Q) (fun t => t.isRight = true) ((T + 1) * per) := by
  unfold multiEnrollmentNativeSigningAdversary
  apply Signing.firstAcceptingLiveSigningAdversary_budget
  exact Signing.decorateSignedMixed_signingBound (keys v.codec v.scalar v.device) (P Q) per hp

/-- Unconditional number of complete native extraction passes, including the
original pass. The eight public positions are four decoration reads and four
verifier rereads. -/
theorem multiEnrollmentNativeExtract_expectedRuns (secret : P256Scalar) (q : Nat)
    (hq : IsQueryBoundP (P (secret • p256Generator)) (fun t => Signing.isSignedNativeMixedQuery t = true) q) :
    expRuns (multiEnrollmentNativeExtract pg messageHash GT HT v P secret q) ≤ (q : ℝ≥0∞) + 9 := by
  have h := (Signing.liveSigning_firstAccepting p256XModOrder p256Generator messageHash secret S (X).slot
    (padded (secret • p256Generator)) (q + 4) (fun _ => True) 1 (fourEll profile limbs cfg.reps cfg.bc)
    (authentication_hashMult (profile := profile) v.device v.scalar messageHash pg GT HT v.ok)
    (fourSlotBounds profile limbs cfg.reps cfg.bc)
    (Signing.decorateSignedMixed_queryBound (keys v.codec v.scalar v.device) _ q hq)).2
  simpa only [multiEnrollmentNativeExtract, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, one_mul,
    add_left_comm, add_assoc, show (4 : ℝ≥0∞) + 4 = 8 by norm_num,
    show (1 : ℝ≥0∞) + 8 = 9 by norm_num] using h

variable [DecidableEq G1] [DecidableEq Tom]

private theorem regroupNativeTerms (loss broken strong reflection cutoff : ℝ≥0∞) :
    loss + broken + strong + reflection + cutoff = broken + (loss + reflection + cutoff) + strong := by
  ac_rfl

/-- Quantitative security for a fixed native request and challenge device.
The same output parser and live signer underpin original verification,
extraction, and the capped strong-forgery experiment. The local split uses
actual log metadata and never assumes that the replay selected Alice. -/
theorem multiEnrollmentNativeAuthenticationTrial (secret : P256Scalar) (hnonzero : secret ≠ 0)
    (hkey : registry.publicKey target = secret • p256Generator) (hsep : registry.Separates target)
    (k : I.K) (schemaWidth : Nat) (nonceBytes : ByteArray) (issued : List (RegisteredPresentationIssuance registry))
    (hwired : (X).Wired)
    (hindexes : ∀ o, v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      PresentationEnrollmentIndexes (codec := v.codec) v.scalar pg v.core registry o)
    (q T per : Nat) (hT : 0 < T)
    (hq : IsQueryBoundP (P (secret • p256Generator)) (fun t => Signing.isSignedNativeMixedQuery t = true) q)
    (hp : IsQueryBoundP (P (secret • p256Generator)) (fun t => t.isRight = true) per)
    (fallback : ByteArray) :
    Pr{let b ← multiEnrollmentNativeVerify pg messageHash GT HT v registry target P secret k schemaWidth nonceBytes}[b = true] ≤
      Pr{let b ← (multiEnrollmentNativeBreak pg messageHash GT HT v registry target P secret
        k schemaWidth nonceBytes issued q)}[b = true] +
      (((q + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
        (T * per : Nat) * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + (1 + (q + 8 : ℝ≥0∞)) / (T : ℝ≥0∞)) +
      Pr{let b ← (multiEnrollmentNativeStrong pg messageHash GT HT v registry target P secret k schemaWidth
        nonceBytes q T fallback)}[b = true] := by
  let W := fun z : LoggedOutput => DeviceRegistrationMatches schemaWidth limbs v.codec.request.params profile cfg ∧
    MultiEnrollmentNativeOriginal pg v registry target k nonceBytes (z.1.1, z.2)
  let bad := MultiEnrollmentNativeBad (profile := profile) pg messageHash GT HT v registry target k schemaWidth nonceBytes issued
  let select := multiEnrollmentNativeTarget (profile := profile) pg v registry target k schemaWidth nonceBytes
  let recover := authenticationRecover (profile := profile) v.device v.scalar messageHash pg GT HT v.ok v.core v.plugins
  have hLocal : ∀ o π log full, (S).ok o = true → W (o, log) → CompatPairs S (X).slot o π →
      Signing.LateOriginalWin p256XModOrder p256Generator (secret • p256Generator) messageHash
        ⟨select (o, log), recover o π, log, full⟩ ∨ bad (o, log) π := by
    intro o π log full hok hw hpair
    have horig := hw.2
    have hresult := presentation_multiEnrollment_originalWin_or_break v.device v.scalar messageHash pg GT HT v.ok
      v.core v.plugins registry hwired k target issued schemaWidth (o, log) π (some ((o, log), π)) log full rfl rfl
      hok horig.scope.issuer ((Signing.loggedSetting_compatPairs S (X).slot (o, log) π).mpr hpair)
      ⟨hw.1, horig.fresh⟩ hsep horig.selected (hindexes o.1 hok horig.scope.issuer)
    rcases hresult with hwin | hbad
    · left
      rw [hkey] at hwin
      simpa only [select, multiEnrollmentNativeTarget, ite_eq_left horig.scope, recover, authenticationRecover,
        presentationRecover, Option.bind] using hwin
    · right
      refine ⟨hok, hw.1, horig, ?_⟩
      rcases hbad with ⟨base, π', heq, hbroken⟩ | ⟨base, π', heq, hforged⟩
      · cases heq
        exact Or.inl hbroken
      · cases heq
        exact Or.inr hforged
  have h := Signing.liveDeviceAuthenticationWithLoggedTarget S (X).slot padded p256XModOrder
    p256Generator messageHash secret 1 (fourEll profile limbs cfg.reps cfg.bc) (q + 4) T per (p256Order - 9)
    p256Generator_ne_zero hT (authentication_hashMult (profile := profile) v.device v.scalar messageHash pg GT HT v.ok)
    (fourSlotBounds profile limbs cfg.reps cfg.bc)
    (Signing.decorateSignedMixed_queryBound (keys v.codec v.scalar v.device) _ q hq)
    (Signing.decorateSignedMixed_signingBound (keys v.codec v.scalar v.device) _ per hp)
    (fun msg => p256_usableNonces_lower secret (messageHash msg) hnonzero) fallback W bad select recover hLocal
  have hv := nativeSigningVerify_registered (profile := profile) v.codec v.scalar v.device p256_order_annihilates
    messageHash pg GT HT v.ok secret schemaWidth (MultiEnrollmentNativeOriginal pg v registry target k nonceBytes)
    (P (secret • p256Generator)) q hq
  dsimp only at h hv
  rw [multiEnrollmentNativeVerify, hv, multiEnrollmentNativeBreak, multiEnrollmentNativeStrong,
    Signing.strongForgeTrial_prEvent]
  simp only [prEvent_norm, decide_eq_true_eq]
  have hpositions : (q : ℝ≥0∞) + 4 + 4 = (q : ℝ≥0∞) + 8 := by
    rw [add_assoc]
    norm_num
  simpa only [multiEnrollmentNativeSigningAdversary, multiEnrollmentNativeExtract, Signing.cappedLoggedSigningAdvantage,
    Nat.cast_one, one_mul, Nat.cast_add, Nat.cast_ofNat, hpositions] using h.trans_eq (regroupNativeTerms _ _ _ _ _)

end DeviceBinding.CanonicalFourSlot
