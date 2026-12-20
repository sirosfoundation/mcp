-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalNativeAuthentication
import DeviceBinding.PreNonceIssuance
import Socket.Proofs.Unforge.Main

/-! # Native presentation authentication after public pre-issuance

The two phases share the records of successful issuance and the adversary's
resulting state. The fresh public nonce selects the verifier request and is
provided to the continuation. All named cryptographic bad events use the same
law for the issuance state and nonce as the original trial.
-/

namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec ENNReal Star Socket

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- The canonical verifier for a public request. A nonce can select the request,
    including its parsers and registry views. -/
structure PreNonceVerifier (G1 Tom Out : Type) (limbs coreCount L : Nat) (cfg : TransferConfig)
    [AddCommGroup G1] [Module BLSScalar G1] (I : Issuer BLSScalar G1 L) (pg : PedGens G1) where
  codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount
  device : CanonicalDevicePort codec Out
  scalar : Fin 3 → ScalarVerifierPort Out
  core : ScalarCorePort (scalar 0) I pg
  plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg
  ok : Out → Bool

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [DecidableEq G1] [DecidableEq Tom] [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (messageHash : ByteArray → P256Scalar) (GT HT : Tom)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
/-- The nonce-specific native prover receives the public signing key. -/
abbrev PreNonceProver (profile : Profile) (limbs reps bits : Nat) (Out : Type) :=
  P256Point → OracleComp
    (Signing.NativeMixedWithSigner (ByteArray × ByteArray) LogicalDeviceKey
      (DeviceAnswer profile limbs reps bits) P256Scalar ByteArray) Out

section Trial

variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
variable (P : PreNonceProver profile limbs cfg.reps cfg.bc Out) (secret : P256Scalar)

local notation "S" => setting (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok
local notation "X" => socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok v.core v.plugins

omit [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq G1] [DecidableEq Tom] in
/-- Every retained statement decodes to the public nonce of this request. -/
theorem verifiedDeviceNonce (nonceBytes : ByteArray) (hNonce : v.codec.request.nonce = nonceBytes) (o : Out) :
    (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).nonce = nonceBytes :=
  ((v.codec.stmt_matches (v.device.statement o)).2.2.2.2).trans hNonce

/-- The native original presentation with one honest live P-256 signer. -/
noncomputable def preNonceNativeVerify (k : I.K) (schemaWidth : Nat) (nonceBytes : ByteArray) : ProbComp Bool :=
  Signing.deviceRun p256XModOrder p256Generator messageHash secret
    (Signing.nativeSignedVerify (keys v.codec v.scalar v.device) (P (secret • p256Generator)) (fun o log =>
      nativeAccepts (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok
        (fun o => (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).nonce = nonceBytes ∧
          DeviceRegistrationMatches schemaWidth limbs v.codec.request.params profile cfg ∧
          Signing.MessageFresh log (signingTarget v.device o).message ∧ v.core.pk ((v.scalar 0).statement o) = I.pk k) o))

open Classical in
private theorem prEvent_decide {A : Type} (trial : ProbComp A) (win : A → Prop) :
    Pr{let b ← (fun z => decide (win z)) <$> trial}[b = true] =
      Pr{let z ← trial}[win z] := by
  simp only [prEvent_norm, decide_eq_true_eq]

open Classical in
/-- The selected compatible pair exposes a concrete socket break or an unissued BBS signature. -/
noncomputable def preNonceNativeBreak (k : I.K) (issued : List (PresentationIssuance L)) (q : Nat) : ProbComp Bool :=
  (fun z => decide (Signing.pairBreak
    (AuthenticationBad (profile := profile) v.device v.scalar messageHash pg GT HT v.ok v.core v.plugins k issued) z.1))
  <$> Signing.deviceRun p256XModOrder p256Generator messageHash secret
    (Signing.signingExtract S (X).slot (Signing.decorateSignedMixed (keys v.codec v.scalar v.device)
      (P (secret • p256Generator))) (q + 4))

open Classical in
/-- The capped late forgery adversary for the native prover, after four padding reads. -/
noncomputable def preNonceNativeStrong (q T : Nat) (fallback : ByteArray) : ProbComp Bool :=
  let padded := fun Q => Signing.decorateSignedMixed (keys v.codec v.scalar v.device) (P Q)
  let target := authenticationTarget (profile := profile) v.device
  let recover := authenticationRecover (profile := profile) v.device v.scalar messageHash pg GT HT v.ok v.core v.plugins
  let client := Signing.firstAcceptingLiveSigningClient S padded (X).slot (q + 4) T
    (fun _ r => target r.out.1) (fun raw => raw.bind (fun o => recover o.1.1 o.2))
  (fun z => decide (Signing.StrongWin p256XModOrder p256Generator (secret • p256Generator) messageHash z.2 z.1.1 z.1.2))
  <$> ((simulateQ (Signing.signingImpl p256XModOrder p256Generator messageHash secret)
    (Signing.lateForgeryReduction client fallback (secret • p256Generator))).run [])

omit [DecidableEq G1] [DecidableEq Tom] in
/-- Its Boolean result measures exactly the original capped advantage. -/
theorem preNonceNativeStrong_prEvent (q T : Nat) (fallback : ByteArray) :
    Pr{let b ← preNonceNativeStrong (profile := profile) pg messageHash GT HT v P secret q T fallback}[b = true] =
      Signing.cappedSigningAdvantage S (X).slot (fun Q => Signing.decorateSignedMixed (keys v.codec v.scalar v.device) (P Q))
        p256XModOrder p256Generator messageHash secret (q + 4) T fallback
        (authenticationTarget (profile := profile) v.device)
        (authenticationRecover (profile := profile) v.device v.scalar messageHash pg GT HT v.ok v.core v.plugins) := by
  unfold preNonceNativeStrong Signing.cappedSigningAdvantage
  exact prEvent_decide _ _

end Trial

private theorem reorderBound {loss bad strong reflection cutoff : ℝ≥0∞} :
    loss + bad + strong + reflection + cutoff = bad + (loss + reflection + cutoff) + strong := by
  ac_rfl

/-- Average the native authentication bound over the actual successful-issuance
    phase and the public nonce. The EV-3 readback agrees with the issuance gate
    for each admitted presentation at the configured issuer key. The
    continuation receives its retained state, the nonce, and Q. -/
theorem preNonceNativeAuthentication
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (encodeNonce : Nonce ↪ ByteArray) (hNonce : ∀ n, (verifier n).codec.request.nonce = encodeNonce n)
    (k : I.K) (schemaWidth : Nat) (secret : P256Scalar) (hnonzero : secret ≠ 0)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (hwired : ∀ nonce, let v := verifier nonce
      (socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT
        v.ok v.core v.plugins).Wired)
    (hpositions : ∀ n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → PreNonceProver profile limbs cfg.reps cfg.bc Out)
    (q T per : Nat) (hT : 0 < T)
    (hq : ∀ st n, IsQueryBoundP (P st n (secret • p256Generator))
      (fun t => Signing.isSignedNativeMixedQuery t = true) q)
    (hp : ∀ st n, IsQueryBoundP (P st n (secret • p256Generator)) (fun t => t.isRight = true) per)
    (fallback : ByteArray) :
    let draw : ProbComp ((State × List (Fin L → BLSScalar)) × Nonce) :=
      preNonceDraw I k (secret • p256Generator) signedIndex enrollment.issuedLimbs pre
    let verify := fun z => preNonceNativeVerify (profile := profile) pg messageHash GT HT
      (verifier z.2) (P z.1.1 z.2) secret k schemaWidth (encodeNonce z.2)
    let breaks := fun z => preNonceNativeBreak (profile := profile) pg messageHash GT HT
      (verifier z.2) (P z.1.1 z.2) secret k (enrolledIssuerLog I k (secret • p256Generator) z.1.2) q
    let strong := fun z => preNonceNativeStrong (profile := profile) pg messageHash GT HT
      (verifier z.2) (P z.1.1 z.2) secret q T fallback
    Pr{let b ← draw >>= verify}[b = true] ≤
      Pr{let b ← draw >>= breaks}[b = true] +
      (((q + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
        (T * per : ℕ) * (2 / ((p256Order - 9 : ℕ) : ℝ≥0∞)) + (1 + (q + 8 : ℝ≥0∞)) / (T : ℝ≥0∞)) +
      Pr{let b ← draw >>= strong}[b = true] := by
  dsimp only
  refine prEvent_bind_le_add3 (preNonceDraw I k (secret • p256Generator) signedIndex enrollment.issuedLimbs pre)
    _ _ _ (· = true) (· = true) (· = true) _ ?_
  intro z hz
  let v := verifier z.2
  have hlog := preNonceDraw_supported I k (secret • p256Generator) signedIndex enrollment.issuedLimbs pre z hz
  have hscope : ∀ o, v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      SingleEnrollmentIssuances (codec := v.codec) v.scalar pg v.core enrollment
        (enrolledIssuerLog I k (secret • p256Generator) z.1.2) o := by
    intro o hok hpk
    obtain ⟨len, hindex⟩ := hpositions z.2 o hok hpk
    exact enrolledIssuerLog_scope (codec := v.codec) k pg v.scalar v.core enrollment z.1.2 signedIndex
      (fun m hm => (hlog m hm).1) o len hindex
  have h := nativePresentationAuthentication (profile := profile) v.device v.scalar messageHash pg GT HT v.ok
    v.core v.plugins (hwired z.2) k schemaWidth secret hnonzero enrollment
    (enrolledIssuerLog I k (secret • p256Generator) z.1.2) hscope (P z.1.1 z.2) q T per hT
    (hq z.1.1 z.2) (hp z.1.1 z.2) fallback
  have hchecked := verifiedDeviceNonce pg (verifier z.2) (encodeNonce z.2) (hNonce z.2)
  rw [preNonceNativeBreak, prEvent_decide, preNonceNativeStrong_prEvent]
  unfold preNonceNativeVerify
  simp only [hchecked, eq_self, true_and]
  exact h.trans_eq reorderBound

end DeviceBinding.CanonicalFourSlot
