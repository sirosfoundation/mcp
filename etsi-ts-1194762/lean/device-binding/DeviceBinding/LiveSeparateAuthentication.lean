-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveSeparateClient

/-! # Registered device authentication with separate challenge oracles and live issuance

The post-nonce client directly addresses root, derivation, scalar, honest
randomized device signing, and enrolled credential issuance ports. The public
device key fixes the enrollment. The extra root/derivation collision term is
paid once on the authenticated original run.
-/

namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec ENNReal Socket Star DeviceBinding.DerivedAuxiliary
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : ℕ} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [DecidableEq G1] [DecidableEq Tom] [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (messageHash : ByteArray → P256Scalar) (GT HT : Tom)
local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc

theorem randomKeyLiveSeparateDeviceAuthentication
    (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (encodeNonce : Nonce ↪ ByteArray) (hNonce : ∀ n, (verifier n).codec.request.nonce = encodeNonce n)
    (k : I.K) (schemaWidth : ℕ) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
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
    (client : State → Nonce → I.PK → LiveSeparateDeviceProver limbs cfg.reps G1 Out L)
    (qH qG qS T per : ℕ) (hT : 0 < T)
    (hH : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (client st n (I.pk k) (d.val • p256Generator))
      (fun t => t.elim (baseCost rootCost) (fun _ => false) = true) qH)
    (hG : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (client st n (I.pk k) (d.val • p256Generator))
      (fun t => t.elim (baseCost derivationCost) (fun _ => false) = true) qG)
    (hS : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (client st n (I.pk k) (d.val • p256Generator))
      (fun t => t.elim (auxCost (fun a => a matches .inl _)) (fun _ => false) = true) qS)
    (hp : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (client st n (I.pk k) (d.val • p256Generator))
      (fun t => t.elim (auxCost Sum.isRight) (fun _ => false) = true) per)
    (fallback : ByteArray) :
    let P := fun st n => serveSeparateDeviceProver I k signedIndex cfg.bx width (client st n)
    let q := qH + qS
    let draw := fun d : {s : P256Scalar // s ≠ 0} =>
      (preNonceDraw I k (d.val • p256Generator) signedIndex
        (signingKeyEnrollment cfg.bx width d).issuedLimbs pre : ProbComp ((State × List (Fin L → BLSScalar)) × Nonce))
    let source := fun d => draw d >>= fun z =>
      separatePreNonceNativeVerify (profile := profile) pg messageHash GT HT (verifier z.2)
        valid (P z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2)
    let native := fun st n => restoreSeparateDeviceProver (profile := profile) valid (P st n)
    let breaks := fun d => draw d >>= fun z =>
      livePolicyBreak (profile := profile) pg messageHash GT HT (verifier z.2) (native z.1.1 z.2) d.val k
        signedIndex (registeredLimbs cfg.bx width (d.val • p256Generator)) q
    let adv := preNonceSigningAdversary (profile := profile) pg messageHash GT HT verifier
      k width signedIndex pre native q T fallback
    Pr{let b ← Signing.sampleSigningKey P256Scalar >>= source}[b = true] ≤
      Pr{let b ← Signing.sampleSigningKey P256Scalar >>= breaks}[b = true] +
      (((q + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
        (T * per : ℕ) * (2 / ((p256Order - 9 : ℕ) : ℝ≥0∞)) +
        (1 + (q + 8 : ℝ≥0∞)) / (T : ℝ≥0∞)) +
      Pr{let b ← Signing.strongForgeExperiment p256XModOrder p256Generator messageHash adv}[b = true] +
      ((qH + 1) * (qH + 1 + qG) : ℝ≥0∞) / Fintype.card BindingDigest := by
  intro P q draw source native breaks adv
  have preserve (d : {s : P256Scalar // s ≠ 0}) (st : State) (n : Nonce) :=
    serveEnrolled_budget I k signedIndex (registeredLimbs cfg.bx width (d.val • p256Generator))
      (client st n (I.pk k) (d.val • p256Generator))
  have hHp := fun d st n => preserve d st n _ qH (hH d st n)
  have hGp := fun d st n => preserve d st n _ qG (hG d st n)
  have hSp := fun d st n => preserve d st n _ qS (hS d st n)
  have hpp := fun d st n => preserve d st n _ per (hp d st n)
  let verify := fun d : {s : P256Scalar // s ≠ 0} => draw d >>= fun z =>
    preNonceNativeVerify (profile := profile) pg messageHash GT HT (verifier z.2)
      (native z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2)
  let gap : ℝ≥0∞ := ((qH + 1) * (qH + 1 + qG) : ℝ≥0∞) / Fintype.card BindingDigest
  have hhop := scoreBind_le_add (Signing.sampleSigningKey P256Scalar) source verify gap (by
    intro d _
    unfold verify source
    exact scoreBind_le_add (draw d) _ _ gap (fun z _ =>
      separatePreNonceNativeVerify_le (profile := profile) pg messageHash GT HT (verifier z.2)
        valid (P z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2) qH qG
        (hHp d z.1.1 z.2) (hGp d z.1.1 z.2)))
  have hb (d : {s : P256Scalar // s ≠ 0}) (st : State) (n : Nonce) :=
    restoreSeparateDeviceProver_budget (profile := profile) valid (P st n) (d.val • p256Generator)
      qH qS per (hHp d st n) (hSp d st n) (hpp d st n)
  let nativeClient (st : State) (n : Nonce) (_ : I.PK) (Q : P256Point) :=
    presentationPort (G1 := G1) (L := L) (native st n Q)
  have hc : ∀ st n, compiledLiveProver (cfg := cfg) k width signedIndex (nativeClient st n) = native st n := by
    intro st n
    funext Q
    exact serving_presentationPort I k signedIndex _ _
  have h := randomKeyLiveIssuerNativeAuthentication (profile := profile) pg messageHash GT HT verifier
    encodeNonce hNonce k schemaWidth width signedIndex hwired hpositions pre nativeClient q T per hT
    (fun d st n => presentationPort_budget _ _ q (hb d st n).1)
    (fun d st n => presentationPort_budget _ _ per (hb d st n).2) fallback
  dsimp only at h
  simp only [hc] at h
  exact hhop.trans (add_le_add h (le_refl gap))

omit [DecidableEq G1] [DecidableEq Tom] in
/-- The source can issue credentials during the presentation. Those requests do
not increase the number of ECDSA signing calls forwarded by the reduction. -/
theorem liveSeparateDeviceSigningAdversary_budget
    (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (client : State → Nonce → I.PK → LiveSeparateDeviceProver limbs cfg.reps G1 Out L)
    (qH qS T per : ℕ) (fallback : ByteArray) (Q : P256Point)
    (hH : ∀ st n, IsQueryBoundP (client st n (I.pk k) Q) (fun t => t.elim (baseCost rootCost) (fun _ => false) = true) qH)
    (hS : ∀ st n, IsQueryBoundP (client st n (I.pk k) Q) (fun t => t.elim (auxCost (fun a => a matches .inl _)) (fun _ => false) = true) qS)
    (hp : ∀ st n, IsQueryBoundP (client st n (I.pk k) Q) (fun t => t.elim (auxCost Sum.isRight) (fun _ => false) = true) per) :
    IsQueryBoundP (preNonceSigningAdversary (profile := profile) pg messageHash GT HT verifier
      k width signedIndex pre (fun st n => restoreSeparateDeviceProver (profile := profile) valid (serveSeparateDeviceProver I k signedIndex cfg.bx width (client st n)))
      (qH + qS) T fallback Q) (fun t => t.isRight = true) ((T + 1) * per) := by
  apply separateDeviceSigningAdversary_budget
  · intro st n
    exact serveEnrolled_budget I k signedIndex _ _ _ qH (hH st n)
  · intro st n
    exact serveEnrolled_budget I k signedIndex _ _ _ qS (hS st n)
  · intro st n
    exact serveEnrolled_budget I k signedIndex _ _ _ per (hp st n)

end DeviceBinding.CanonicalFourSlot
