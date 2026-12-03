-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveSeparateReplay

/-! # Device authentication with one enrolled issuer available throughout

The issuer and the honest randomized device have independent keys. Both are
drawn in the authentication experiment. The ordinary BBS forgery challenger
answers the credential reduction through all physical replays. The residual
event records extracted core or binding breaks and signatures under a different
domain. Fixing the enrollment restricts the signed key limbs, while the other
attributes and the time of eligible issuance remain under the client's control.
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

theorem randomKeyLiveSeparateCredentialAuthentication
    (valid : cfg.Valid)
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (encodeNonce : Nonce ↪ ByteArray) (hNonce : ∀ n, (verifier n).codec.request.nonce = encodeNonce n)
    (sg : SigGens G1 L) (fixedGenerators : ∀ n, (verifier n).core.sg = sg)
    (schemaWidth : ℕ) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (hwired : ∀ n, let v := verifier n
      (socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT
        v.ok v.core v.plugins).Wired)
    (hpositions : ∀ (k : I.K) n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (client : State → Nonce → I.PK → LiveSeparateDeviceProver limbs cfg.reps G1 Out L)
    (qH qG qS T per : ℕ) (hT : 0 < T)
    (hH : ∀ (k : I.K) (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (client st n (I.pk k) (d.val • p256Generator))
      (fun t => t.elim (baseCost rootCost) (fun _ => false) = true) qH)
    (hG : ∀ (k : I.K) (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (client st n (I.pk k) (d.val • p256Generator))
      (fun t => t.elim (baseCost derivationCost) (fun _ => false) = true) qG)
    (hS : ∀ (k : I.K) (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (client st n (I.pk k) (d.val • p256Generator))
      (fun t => t.elim (auxCost (fun a => a matches .inl _)) (fun _ => false) = true) qS)
    (hp : ∀ (k : I.K) (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (client st n (I.pk k) (d.val • p256Generator))
      (fun t => t.elim (auxCost Sum.isRight) (fun _ => false) = true) per)
    (fallback : ByteArray) :
    let keys := Signing.sampleSigningKey P256Scalar
    let values := fun d : {s : P256Scalar // s ≠ 0} => registeredLimbs cfg.bx width (d.val • p256Generator)
    let draw := fun k (d : {s : P256Scalar // s ≠ 0}) =>
      (preNonceDraw I k (d.val • p256Generator) signedIndex (values d) pre :
        ProbComp ((State × IssuedVectors L) × Nonce))
    let P := fun k st n => serveSeparateDeviceProver I k signedIndex cfg.bx width (client st n)
    let native := fun k st n => restoreSeparateDeviceProver (profile := profile) valid (P k st n)
    let source := fun k (d : {s : P256Scalar // s ≠ 0}) => draw k d >>= fun z =>
      separatePreNonceNativeVerify (profile := profile) pg messageHash GT HT (verifier z.2)
        valid (P k z.1.1 z.2) d.val k schemaWidth (encodeNonce z.2)
    let q := qH + qS
    let residual := fun k (d : {s : P256Scalar // s ≠ 0}) => draw k d >>= fun z =>
      residualCredentialTrial pg messageHash GT HT (verifier z.2) (native k z.1.1 z.2) d.val k q
    let openClient := fun st n pk => openSeparateProver (profile := profile) valid (client st n pk)
    let bbs := fun pk => do
      let d ← Signing.ReplayAuxiliary.embed (Aux := SignSpec BLSScalar G1 L) keys
      simulateQ (forwardEnrollment signedIndex (values d))
        (acrossNonceCandidate pg messageHash GT HT verifier d.val pre openClient pk q)
    let ecdsa := fun k => preNonceSigningAdversary (profile := profile) pg messageHash GT HT verifier
      k width signedIndex pre (native k) q T fallback
    let device := fun Q => do
      let k ← Signing.ReplayAuxiliary.embed (Aux := ByteArray →ₒ Option (Signing.Signature P256Scalar)) I.keyGen
      ecdsa k Q
    let loss : ℝ≥0∞ := ((q + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
        (T * per : ℕ) * (2 / ((p256Order - 9 : ℕ) : ℝ≥0∞)) + (1 + (q + 8 : ℝ≥0∞)) / (T : ℝ≥0∞)
    let hop : ℝ≥0∞ := ((qH + 1) * (qH + 1 + qG) : ℝ≥0∞) / Fintype.card BindingDigest
    Pr{let b ← I.keyGen >>= fun k => keys >>= source k}[b = true] ≤
      Pr{let b ← I.keyGen >>= fun k => keys >>= residual k}[b = true] +
      Pr{let b ← forgeExp I sg bbs}[b = true] + loss +
      Pr{let b ← Signing.strongForgeExperiment p256XModOrder p256Generator messageHash device}[b = true] + hop := by
  intro keys values draw P native source q residual openClient bbs ecdsa device loss hop
  let breaks := fun k (d : {s : P256Scalar // s ≠ 0}) => draw k d >>= fun z =>
    livePolicyBreak (profile := profile) pg messageHash GT HT (verifier z.2) (native k z.1.1 z.2)
      d.val k signedIndex (values d) q
  let strong := fun k => Signing.strongForgeExperiment p256XModOrder p256Generator messageHash (ecdsa k)
  have byKey (k : I.K) : Pr{let b ← keys >>= source k}[b = true] ≤
      Pr{let b ← keys >>= breaks k}[b = true] + loss + Pr{let b ← strong k}[b = true] + hop := by
    have en (d : {s : P256Scalar // s ≠ 0}) : (signingKeyEnrollment cfg.bx width d).issuedLimbs = values d := by
      unfold values registeredLimbs
      split
      · rfl
      · rename_i h
        exact (h (smul_ne_zero d.property p256Generator_ne_zero)).elim
    have h := randomKeyLiveSeparateDeviceAuthentication (profile := profile) pg messageHash GT HT valid verifier
      encodeNonce hNonce k schemaWidth width signedIndex hwired (hpositions k) pre client qH qG qS T per hT
      (hH k) (hG k) (hS k) (hp k) fallback
    dsimp only at h
    simp only [en] at h
    exact h
  have auth := Socket.prEvent_bind_le_add3 I.keyGen (fun k => keys >>= source k)
    (fun k => keys >>= breaks k) strong (· = true) (· = true) (· = true) (loss + hop)
    (fun k _ => by simpa only [add_assoc, add_comm, add_left_comm] using byKey k)
  have serving (k : I.K) (st : State) (n : Nonce) :
      compiledLiveProver (cfg := cfg) k width signedIndex (openClient st n) = native k st n :=
    serving_openSeparateProver I k valid width signedIndex (client st n)
  have cred := randomDevicePresentationBreak_forge (profile := profile) pg messageHash GT HT verifier
    sg width signedIndex pre openClient q fixedGenerators
  dsimp only at cred
  simp only [serving] at cred
  change Pr{let b ← keys >>= fun d => I.keyGen >>= fun k => breaks k d}[b = true] ≤
    Pr{let b ← keys >>= fun d => I.keyGen >>= fun k => residual k d}[b = true] +
    Pr{let b ← forgeExp I sg bbs}[b = true] at cred
  rw [(EvalDistEq.bind_bind_swap keys I.keyGen (fun d k => breaks k d)).prEvent_eq,
    (EvalDistEq.bind_bind_swap keys I.keyGen (fun d k => residual k d)).prEvent_eq] at cred
  have final := auth.trans (add_le_add_left (add_le_add_left cred (loss + hop)) (Pr{let b ← I.keyGen >>= strong}[b = true]))
  have deviceGame := strongForgeExperiment_mixture p256XModOrder p256Generator messageHash I.keyGen ecdsa
  rw [← deviceGame.prEvent_eq (· = true)]
  simpa only [strong, add_assoc, add_comm, add_left_comm] using final

end DeviceBinding.CanonicalFourSlot
