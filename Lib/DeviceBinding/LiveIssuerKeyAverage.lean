-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveIssuerAuthentication
import DeviceBinding.PreNonceKeyAverage

/-! # Authentication across the nonce, averaged over real randomized device keys

The prelude uses the ordinary pre-nonce credential issuer. The continuation
receives the fresh nonce and keeps the same credential port throughout each
original or replayed presentation. The ECDSA reduction sees only the device
public key and its signing oracle. Successful eligible issuance in a replay
cannot invalidate the off-policy signature case.
-/

namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec ENNReal Rewinding Star Socket

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (messageHash : ByteArray → P256Scalar) (GT HT : Tom)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc

abbrev LiveNativeProver (profile : Profile) (limbs reps bits : Nat) (G1 Out : Type) (L : Nat) :=
  P256Point → OracleComp
    (Signing.NativeMixedWithSigner (ByteArray × ByteArray) LogicalDeviceKey
      (DeviceAnswer profile limbs reps bits) P256Scalar ByteArray + SignSpec BLSScalar G1 L) Out

noncomputable def compiledLiveProver (k : I.K)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (client : I.PK → LiveNativeProver profile limbs cfg.reps cfg.bc G1 Out L) :
    PreNonceProver profile limbs cfg.reps cfg.bc Out := fun Q =>
  simulateQ (serveEnrolled I k signedIndex (registeredLimbs cfg.bx width Q)) (client (I.pk k) Q)

variable [DecidableEq G1] [DecidableEq Tom]

open Classical in
noncomputable def livePolicyBreak
    (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (P : PreNonceProver profile limbs cfg.reps cfg.bc Out) (secret : P256Scalar)
    (k : I.K) (signedIndex : Fin limbs → Fin L) (values : List Nat) (q : Nat) : ProbComp Bool :=
  let S := setting (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok
  let X := socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok v.core v.plugins
  (fun z => decide (Signing.pairBreak
    (offPolicyAuthenticationBad (profile := profile) v.device v.scalar messageHash pg GT HT v.ok v.core v.plugins k
      signedIndex values) z.1)) <$>
    Signing.deviceRun p256XModOrder p256Generator messageHash secret
      (Signing.signingExtract S X.slot (Signing.decorateSignedMixed (keys v.codec v.scalar v.device)
        (P (secret • p256Generator))) (q + 4))

open Classical in
private theorem decide_event {A : Type} (trial : ProbComp A) (win : A → Prop) :
    Pr{let b ← (fun z => decide (win z)) <$> trial}[b = true] = Pr{let z ← trial}[win z] := by
  simp only [prEvent_norm, decide_eq_true_eq]

private theorem reorderLiveBound {loss bad strong reflection cutoff : ℝ≥0∞} :
    loss + bad + strong + reflection + cutoff = bad + (loss + reflection + cutoff) + strong := by
  ac_rfl

/-- The nonce is sampled after any pre-issuance, and the same enrolled BBS
issuer remains available to the adaptive client after that nonce. The strong
ECDSA game is averaged over its actual uniform nonzero signing key. -/
theorem randomKeyLiveIssuerNativeAuthentication
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (encodeNonce : Nonce ↪ ByteArray) (hNonce : ∀ n, (verifier n).codec.request.nonce = encodeNonce n)
    (k : I.K) (schemaWidth : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (hwired : ∀ n, let v := verifier n
      (socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT
        v.ok v.core v.plugins).Wired)
    (hpositions : ∀ n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (client : State → Nonce → I.PK → LiveNativeProver profile limbs cfg.reps cfg.bc G1 Out L)
    (q T per : ℕ) (hT : 0 < T)
    (hq : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (client st n (I.pk k) (d.val • p256Generator))
      (fun t => t.elim Signing.isSignedNativeMixedQuery (fun _ => false) = true) q)
    (hp : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (client st n (I.pk k) (d.val • p256Generator))
      (fun t => t.elim Sum.isRight (fun _ => false) = true) per)
    (fallback : ByteArray) :
    let P := fun st n => compiledLiveProver (cfg := cfg) k width signedIndex (client st n)
    let draw := fun d : {s : P256Scalar // s ≠ 0} =>
      (preNonceDraw I k (d.val • p256Generator) signedIndex
        (signingKeyEnrollment cfg.bx width d).issuedLimbs pre : ProbComp ((State × List (Fin L → BLSScalar)) × Nonce))
    let verify := fun d => draw d >>= fun z =>
      preNonceNativeVerify (profile := profile) pg messageHash GT HT
        (verifier z.2) (P z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2)
    let breaks := fun d => draw d >>= fun z =>
      livePolicyBreak (profile := profile) pg messageHash GT HT (verifier z.2) (P z.1.1 z.2) d.val k
        signedIndex (registeredLimbs cfg.bx width (d.val • p256Generator)) q
    let adv := preNonceSigningAdversary (profile := profile) pg messageHash GT HT verifier
      k width signedIndex pre P q T fallback
    Pr{let b ← Signing.sampleSigningKey P256Scalar >>= verify}[b = true] ≤
      Pr{let b ← Signing.sampleSigningKey P256Scalar >>= breaks}[b = true] +
      (((q + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
        (T * per : ℕ) * (2 / ((p256Order - 9 : ℕ) : ℝ≥0∞)) + (1 + (q + 8 : ℝ≥0∞)) / (T : ℝ≥0∞)) +
      Pr{let b ← Signing.strongForgeExperiment p256XModOrder p256Generator messageHash adv}[b = true] := by
  intro P draw verify breaks adv
  rw [Signing.strongForgeExperiment_eq]
  refine prEvent_bind_le_add3 (Signing.sampleSigningKey P256Scalar) verify breaks
    (fun d => Signing.strongForgeTrial p256XModOrder p256Generator messageHash adv d.val)
    (· = true) (· = true) (· = true) _ ?_
  intro d _
  simp only [adv, preNonceSigningAdversary_trial]
  apply prEvent_bind_le_add3
  intro z _
  let v := verifier z.2
  have h := liveIssuerNativeAuthentication (profile := profile) v.device v.scalar messageHash pg GT HT v.ok
    v.core v.plugins (hwired z.2) k schemaWidth d.val d.property width signedIndex (hpositions z.2)
    (client z.1.1 z.2) q T per hT (hq d z.1.1 z.2) (hp d z.1.1 z.2) fallback
  have hcheck := verifiedDeviceNonce pg (verifier z.2) (encodeNonce z.2) (hNonce z.2)
  change Pr{let b ← (preNonceNativeVerify (profile := profile) pg messageHash GT HT v (P z.1.1 z.2) d.val k
    schemaWidth (encodeNonce z.2))}[b = true] ≤ _
  rw [livePolicyBreak, decide_event, preNonceNativeStrong_prEvent]
  unfold preNonceNativeVerify
  simp only [v, hcheck, eq_self, true_and]
  exact h.trans_eq reorderLiveBound

omit [DecidableEq G1] [DecidableEq Tom] in
/-- The reduction forwards at most the ordinary capped number of device-signing
queries even when credential requests may be interleaved after the nonce. -/
theorem liveIssuerSigningAdversary_budget
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (client : State → Nonce → I.PK → LiveNativeProver profile limbs cfg.reps cfg.bc G1 Out L)
    (q T per : ℕ) (fallback : ByteArray) (Q : P256Point)
    (hp : ∀ st n, IsQueryBoundP (client st n (I.pk k) Q)
      (fun t => t.elim Sum.isRight (fun _ => false) = true) per) :
    IsQueryBoundP (preNonceSigningAdversary (profile := profile) pg messageHash GT HT verifier
      k width signedIndex pre (fun st n => compiledLiveProver (cfg := cfg) k width signedIndex (client st n))
      q T fallback Q) (fun t => t.isRight = true) ((T + 1) * per) := by
  apply preNonceSigningAdversary_budget
  intro st n
  exact serveEnrolled_budget I k signedIndex _ _ Sum.isRight per (hp st n)

end DeviceBinding.CanonicalFourSlot
