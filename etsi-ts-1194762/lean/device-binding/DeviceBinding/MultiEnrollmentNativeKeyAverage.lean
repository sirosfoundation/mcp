-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MultiEnrollmentNativeAuthentication

/-! # Native multiple-enrollment authentication for an honest random Alice

The only input the signing adversary receives from the P-256 challenger is the
public key. The registry and pre-issuance adversary may use that public key.
The private signing scalar is sampled by the ordinary strong experiment.
-/

namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec ENNReal Star Socket

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (messageHash : ByteArray → P256Scalar) (GT HT : Tom)
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg) (encodeNonce : Nonce ↪ ByteArray)

local notation "PublicKey" => {Q : P256Point // Q ≠ 0}
local notation "Secret" => {d : P256Scalar // d ≠ 0}
local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc

variable {Id : PublicKey → Type}
variable (registry : ∀ Q, PresentationEnrollmentRegistry (Id Q) L cfg.bx limbs) (target : ∀ Q, Id Q) (k : I.K)
variable (pre : ∀ Q, MultiEnrollmentPreNonce.Pre (Id := Id Q) (G1 := G1) (L := L) (State := State) I.PK)
variable (P : State → Nonce → PreNonceProver profile limbs cfg.reps cfg.bc Out)

/-- The signer challenge controls the public Alice key used by the issuer
prelude and the verifier. -/
noncomputable def multiEnrollmentRandomNativeSigningAdversary (schemaWidth q T : Nat) (fallback : ByteArray)
    (Q : P256Point) : OracleComp (Signing.SigningSpec P256Scalar ByteArray) (ByteArray × Signing.Signature P256Scalar) := by
  classical
  exact if hQ : Q ≠ 0 then
    multiEnrollmentPreNonceNativeSigningAdversary pg messageHash GT HT verifier encodeNonce (registry ⟨Q, hQ⟩)
      (target ⟨Q, hQ⟩) k (pre ⟨Q, hQ⟩) P schemaWidth q T fallback Q
  else pure (fallback, (0, 0))

/-- The public-key-only adversary preserves the same explicit signing budget. -/
theorem multiEnrollmentRandomNativeSigningAdversary_budget (schemaWidth q T per : Nat)
    (fallback : ByteArray) (Q : P256Point)
    (hp : ∀ st n, IsQueryBoundP (P st n Q) (fun t => t.isRight = true) per) :
    IsQueryBoundP (multiEnrollmentRandomNativeSigningAdversary pg messageHash GT HT verifier encodeNonce
      registry target k pre P schemaWidth q T fallback Q) (fun t => t.isRight = true) ((T + 1) * per) := by
  unfold multiEnrollmentRandomNativeSigningAdversary
  split
  · apply multiEnrollmentPreNonceNativeSigningAdversary_budget
    exact hp
  · simp

variable [DecidableEq G1] [DecidableEq Tom]

/-- Average original authentication, actual BBS pre-issuance, and retained
breaks over a uniform nonzero Alice secret. The ECDSA term is the ordinary
strong experiment for the same public-key-only adversary. -/
theorem multiEnrollmentRandomNativeAuthentication
    (hkey : ∀ Q, (registry Q).publicKey (target Q) = Q.val)
    (hsep : ∀ Q, (registry Q).Separates (target Q))
    (schemaWidth : Nat)
    (hwired : ∀ n, let v := verifier n
      (socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT
        v.ok v.core v.plugins).Wired)
    (hindexes : ∀ Q n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      PresentationEnrollmentIndexes (codec := v.codec) v.scalar pg v.core (registry Q) o)
    (q T per : Nat) (hT : 0 < T)
    (hq : ∀ Q : PublicKey, ∀ st n, IsQueryBoundP (P st n Q.val)
      (fun t => Signing.isSignedNativeMixedQuery t = true) q)
    (hp : ∀ Q : PublicKey, ∀ st n, IsQueryBoundP (P st n Q.val) (fun t => t.isRight = true) per)
    (fallback : ByteArray) :
    let toPublic := fun d : Secret => (⟨d.val • p256Generator, smul_ne_zero d.property p256Generator_ne_zero⟩ : PublicKey)
    let draw := fun Q => (MultiEnrollmentPreNonce.preNonceDraw (registry Q) I k (pre Q) :
      ProbComp ((State × MultiEnrollmentPreNonce.IssueLog (registry Q)) × Nonce))
    let verify := fun d : Secret =>
      let Q := toPublic d
      draw Q >>= fun z => multiEnrollmentNativeVerify pg messageHash GT HT (verifier z.2) (registry Q) (target Q)
        (P z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2)
    let breaks := fun d : Secret =>
      let Q := toPublic d
      draw Q >>= fun z => multiEnrollmentNativeBreak pg messageHash GT HT (verifier z.2) (registry Q) (target Q)
        (P z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2) z.1.2 q
    let adv := multiEnrollmentRandomNativeSigningAdversary pg messageHash GT HT verifier encodeNonce
      registry target k pre P schemaWidth q T fallback
    Pr{let b ← Signing.sampleSigningKey P256Scalar >>= verify}[b = true] ≤
      Pr{let b ← Signing.sampleSigningKey P256Scalar >>= breaks}[b = true] +
      (((q + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
        (T * per : Nat) * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + (1 + (q + 8 : ℝ≥0∞)) / (T : ℝ≥0∞)) +
      Pr{let b ← Signing.strongForgeExperiment p256XModOrder p256Generator messageHash adv}[b = true] := by
  intro toPublic draw verify breaks adv
  rw [Signing.strongForgeExperiment_eq]
  refine prEvent_bind_le_add3 (Signing.sampleSigningKey P256Scalar) verify breaks
    (fun d => Signing.strongForgeTrial p256XModOrder p256Generator messageHash adv d.val)
    (· = true) (· = true) (· = true) _ ?_
  intro d _
  let Q := toPublic d
  have h := multiEnrollmentPreNonceNativeAuthentication pg messageHash GT HT verifier encodeNonce
    (registry Q) (target Q) k (pre Q) P d.val d.property (hkey Q) (hsep Q) schemaWidth hwired (hindexes Q)
    q T per hT (hq Q) (hp Q) fallback
  have he : adv (d.val • p256Generator) =
      multiEnrollmentPreNonceNativeSigningAdversary pg messageHash GT HT verifier encodeNonce
        (registry Q) (target Q) k (pre Q) P schemaWidth q T fallback Q.val := by
    simp only [adv, multiEnrollmentRandomNativeSigningAdversary, dite_eq_left Q.property, Q, toPublic]
  simpa only [Signing.strongForgeTrial, he, Q, draw, verify, breaks] using h

end DeviceBinding.CanonicalFourSlot
