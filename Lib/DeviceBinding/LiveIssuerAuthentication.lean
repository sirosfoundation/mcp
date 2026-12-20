-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveIssuerClient
import DeviceBinding.LiveIssuerPolicy
import DeviceBinding.CanonicalNativeAuthentication
import DeviceBinding.CanonicalEnrollment

/-! # Authentication with live single-enrollment credential issuance

The adversary receives its request before running and may issue or renew a
credential at any point in the native-oracle presentation, including replays.
It requests credentials at their signed scalar vectors. The issuer validates
the enrolled public key limbs on every successful response. The same
public-key-only adversary is used on every pass; only the honest credential
handler has the BBS signing key.

The break term tests a valid core signature outside the enrolled domain or
limb policy (hence fresh even in the full physical issuer log) or a named
binding/key break. The enumeration used in the proof never enters any
experiment on either side of the final bound.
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

local notation "Ports" => Signing.NativeMixedWithSigner (ByteArray × ByteArray) LogicalDeviceKey DeviceView P256Scalar ByteArray

/-- Public enrollment used by the BBS issuer. A sampled signing key always
has a nonidentity public key. -/
noncomputable def registeredLimbs (width : Nat) (hw : width = 64 ∨ width = 96 ∨ width = 128)
    (Q : P256Point) : List Nat :=
  if hQ : Q ≠ 0 then (canonicalDeviceEnrollment width hw Q hQ).issuedLimbs else []

/-- A fixed valid public request, with the credential port open throughout the
presentation and the original device-message freshness guard. -/
theorem liveIssuerNativeAuthentication
    (hwired : (X).Wired) (k : I.K) (schemaWidth : Nat) (secret : P256Scalar) (hnonzero : secret ≠ 0)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (hpositions : ∀ o, ok o = true → core.pk ((scalar 0).statement o) = I.pk k →
      ∃ len : (core.committedIndexes ((scalar 0).statement o)).length = coreCount,
        ∀ j, (core.committedIndexes ((scalar 0).statement o))[(codec.request.corePosition j).val]'
          (by simpa only [len] using (codec.request.corePosition j).isLt) = signedIndex j)
    (client : I.PK → P256Point → OracleComp (Ports + SignSpec BLSScalar G1 L) Out)
    (q T per : Nat) (hT : 0 < T)
    (hq : IsQueryBoundP (client (I.pk k) (secret • p256Generator))
      (fun t => t.elim Signing.isSignedNativeMixedQuery (fun _ => false) = true) q)
    (hp : IsQueryBoundP (client (I.pk k) (secret • p256Generator))
      (fun t => t.elim Sum.isRight (fun _ => false) = true) per)
    (fallback : ByteArray) :
    let P := fun Q => simulateQ (serveEnrolled I k signedIndex (registeredLimbs cfg.bx width Q)) (client (I.pk k) Q)
    let key := keys codec scalar device
    let padded := fun Q => Signing.decorateSignedMixed key (P Q)
    let allowed := fun (o : Out) (log : Log) =>
      Signing.MessageFresh log (signingTarget device o).message ∧ core.pk ((scalar 0).statement o) = I.pk k
    let native := Signing.nativeSignedVerify key (P (secret • p256Generator)) (fun o log => nativeAccepts
      (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok
      (fun o => DeviceRegistrationMatches schemaWidth limbs codec.request.params profile cfg ∧ allowed o log) o)
    let bad := offPolicyAuthenticationBad (profile := profile) device scalar messageHash pg GT HT ok core plugins k
      signedIndex (registeredLimbs cfg.bx width (secret • p256Generator))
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
  intro P
  let Q := secret • p256Generator
  have hn : Q ≠ 0 := smul_ne_zero hnonzero p256Generator_ne_zero
  let en := canonicalDeviceEnrollment cfg.bx width Q hn
  let values := registeredLimbs cfg.bx width Q
  have hvalues : values = en.issuedLimbs := by simp [values, registeredLimbs, hn, en]
  let records := enrolledIssuerLog I k Q (eligibleVectors signedIndex values)
  have scope : ∀ o, ok o = true → core.pk ((scalar 0).statement o) = I.pk k →
      SingleEnrollmentIssuances (codec := codec) scalar pg core en records o := by
    intro o ho hk
    obtain ⟨len, hidx⟩ := hpositions o ho hk
    apply enrolledIssuerLog_scope (codec := codec) k pg scalar core en _ signedIndex _ o len hidx
    intro m hm
    rw [← hvalues]
    exact (mem_eligibleVectors signedIndex values m).mp hm
  have hbad : AuthenticationBad (profile := profile) device scalar messageHash pg GT HT ok core plugins k records =
      offPolicyAuthenticationBad device scalar messageHash pg GT HT ok core plugins k signedIndex values := by
    funext o π
    exact propext (policyAuthenticationBad_iff device scalar messageHash pg GT HT ok core plugins k Q
      signedIndex values o π)
  have h := nativePresentationAuthentication device scalar messageHash pg GT HT ok core plugins hwired k
    schemaWidth secret hnonzero en records scope P q T per hT
    (serveEnrolled_budget I k signedIndex values _ _ q hq)
    (serveEnrolled_budget I k signedIndex values _ _ per hp) fallback
  dsimp only at h ⊢
  rwa [hbad] at h

end DeviceBinding.CanonicalFourSlot
