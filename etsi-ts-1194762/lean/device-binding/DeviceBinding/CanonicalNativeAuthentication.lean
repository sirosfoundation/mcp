-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalLiveAuthentication
import DeviceBinding.CanonicalSigningMixed

/-! # Authentication from the registered native mixed verifier

The adversary queries native scalar and device interfaces and one live signing
port. The verifier applies registration, issuer-key and original-message freshness
checks. The reduction charges the four decoration and four verifier lookups.
-/

namespace DeviceBinding.CanonicalFourSlot

open OracleComp OracleSpec ENNReal Star Socket

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out : Type} {limbs coreCount L : ℕ} {profile : Profile} {cfg : TransferConfig}
variable {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [DecidableEq G1] [DecidableEq Tom]
variable (device : CanonicalDevicePort codec Out) (scalar : Fin 3 → ScalarVerifierPort Out)
variable (messageHash : ByteArray → P256Scalar) (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "DeviceView" => DeviceAnswer profile limbs cfg.reps cfg.bc
local notation "Log" => Signing.Log P256Scalar ByteArray
local notation "LoggedOutput" => (Out × (Fin 4 → Answer)) × Log
local notation "S" => setting (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok
local notation "X" => socket (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins

/-- The probability of a registered, original-message-fresh native authentication
is bounded by the actual capped P-256 signing adversary and the extraction break
terms. The native public-query budget is `q`; `per` charges signing calls per
complete pass. The issuing-key scope is inherited from the live positional theorem. -/
theorem nativePresentationAuthentication
    (hwired : (X).Wired) (k : I.K) (schemaWidth : ℕ) (secret : P256Scalar) (hnonzero : secret ≠ 0)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (issued : List (PresentationIssuance L))
    (hscope : ∀ o, ok o = true → core.pk ((scalar 0).statement o) = I.pk k →
      SingleEnrollmentIssuances (codec := codec) scalar pg core enrollment issued o)
    (P : P256Point → OracleComp
      (Signing.NativeMixedWithSigner (ByteArray × ByteArray) LogicalDeviceKey DeviceView P256Scalar ByteArray) Out)
    (q T per : ℕ) (hT : 0 < T)
    (hq : IsQueryBoundP (P (secret • p256Generator)) (fun t => Signing.isSignedNativeMixedQuery t = true) q)
    (hp : IsQueryBoundP (P (secret • p256Generator)) (fun t => t.isRight = true) per)
    (fallback : ByteArray) :
    let key := keys codec scalar device
    let padded := fun Q => Signing.decorateSignedMixed key (P Q)
    let allowed := fun (o : Out) (log : Log) =>
      Signing.MessageFresh log (signingTarget device o).message ∧ core.pk ((scalar 0).statement o) = I.pk k
    let native := Signing.nativeSignedVerify key (P (secret • p256Generator)) (fun o log => nativeAccepts
      (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok
      (fun o => DeviceRegistrationMatches schemaWidth limbs codec.request.params profile cfg ∧ allowed o log) o)
    let bad := AuthenticationBad (profile := profile) device scalar messageHash pg GT HT ok core plugins k issued
    let target := authenticationTarget (profile := profile) device
    let recover := authenticationRecover (profile := profile) device scalar messageHash pg GT HT ok core plugins
    let verify := Signing.deviceRun p256XModOrder p256Generator messageHash secret native
    let extract := Signing.deviceRun p256XModOrder p256Generator messageHash secret
      (Signing.signingExtract S (X).slot (padded (secret • p256Generator)) (q + 4))
    Pr{let b ← verify}[b = true] ≤ ((q + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
      Pr{let z ← extract}[Signing.pairBreak bad z.1] +
      Signing.cappedSigningAdvantage S (X).slot padded p256XModOrder p256Generator messageHash secret (q + 4) T
        fallback target recover +
      (T * per : ℕ) * (2 / ((p256Order - 9 : ℕ) : ℝ≥0∞)) + (1 + (q + 8 : ℝ≥0∞)) / (T : ℝ≥0∞) := by
  let key := keys codec scalar device
  let padded := fun Q => Signing.decorateSignedMixed key (P Q)
  let allowed (o : Out) (log : Log) :=
    Signing.MessageFresh log (signingTarget device o).message ∧ core.pk ((scalar 0).statement o) = I.pk k
  have hw : (fun z : LoggedOutput => DeviceRegistrationMatches schemaWidth limbs codec.request.params profile cfg ∧
      allowed z.1.1 z.2) = AuthenticationEligible (profile := profile) device scalar pg core k schemaWidth := by
    funext z
    apply propext
    exact and_assoc.symm
  have hv := nativeSigningVerify_registered (profile := profile) codec scalar device p256_order_annihilates
    messageHash pg GT HT ok secret schemaWidth (fun z => allowed z.1 z.2) (P (secret • p256Generator)) q hq
  have hb := livePresentationAuthentication (profile := profile) device scalar messageHash pg GT HT ok core plugins
    hwired k schemaWidth secret hnonzero enrollment issued hscope padded (q + 4) T per hT
    (Signing.decorateSignedMixed_queryBound key _ q hq) (Signing.decorateSignedMixed_signingBound key _ per hp) fallback
  dsimp only at hv hb ⊢
  rw [hw] at hv
  have h := hv.trans_le hb
  simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc, show (4 : ℝ≥0∞) + 4 = 8 by norm_num] using h

end DeviceBinding.CanonicalFourSlot
