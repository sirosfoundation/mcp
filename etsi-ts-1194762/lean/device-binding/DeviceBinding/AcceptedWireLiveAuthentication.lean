-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AcceptedWireAuthentication
import DeviceBinding.LiveSeparateCredentialAuthentication

/-! # Accepted device bytes with enrolled credential issuance throughout

All signed limb indices and the external nonce are selected by the wire reader.
Every successful credential request in this experiment has those limbs fixed to
the enrolled public device key, including requests made during extraction
replays. Other attributes are chosen by the client. The randomized device key
and the BBS issuer key are drawn independently. The ECDSA message hash is a
fixed function in this separate-challenge-oracle theorem.
-/
namespace DeviceBinding.AcceptedTranscript
open OracleComp OracleSpec ENNReal Socket CanonicalFourSlot DeviceBinding.DerivedAuxiliary
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable {G1 Tom Out Nonce State : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [DecidableEq G1] [DecidableEq Tom] [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} {pg : PedGens G1}
variable {request : RegisteredRequest limbs coreCount L}
variable {g1 : ByteArray → Option G1} {tom : ByteArray → Option Tom}
local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc

theorem parsedWireLiveCredentialAuthentication (messageHash : ByteArray → P256Scalar) (GT HT : Tom)
    (valid : cfg.Valid) (encodeNonce : Nonce ↪ ByteArray)
    (layout : ∀ n : Nonce, WirePorts I pg cfg request (encodeNonce n) g1 tom Out)
    (scalarWired : ∀ n, (layout n).retained.ScalarWired)
    (sg : SigGens G1 L) (fixedGenerators : ∀ n, (layout n).bbs.sg = sg)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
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
    let verifier := fun n => (layout n).retained.verifier
    let signedIndex := request.layout.limbsSignedIndex
    let keys := Signing.sampleSigningKey P256Scalar
    let values := fun d : {s : P256Scalar // s ≠ 0} => registeredLimbs cfg.bx width (d.val • p256Generator)
    let draw := fun k (d : {s : P256Scalar // s ≠ 0}) =>
      (preNonceDraw I k (d.val • p256Generator) signedIndex (values d) pre :
        ProbComp ((State × IssuedVectors L) × Nonce))
    let P := fun k st n => serveSeparateDeviceProver I k signedIndex cfg.bx width (client st n)
    let native := fun k st n => restoreSeparateDeviceProver (profile := profile) valid (P k st n)
    let source := fun k (d : {s : P256Scalar // s ≠ 0}) => draw k d >>= fun z =>
      separatePreNonceNativeVerify (profile := profile) pg messageHash GT HT (verifier z.2)
        valid (P k z.1.1 z.2) d.val k L (encodeNonce z.2)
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
  let verifier := fun n => (layout n).retained.verifier
  refine randomKeyLiveSeparateCredentialAuthentication (profile := profile) pg messageHash GT HT valid verifier
    encodeNonce (fun _ => rfl) sg fixedGenerators L width request.layout.limbsSignedIndex
    ?_ ?_ pre client qH qG qS T per hT hH hG hS hp fallback
  · intro n
    let p := (layout n).retained
    exact preNonceVerifier_socket_wired request (encodeNonce n) g1 tom _ p.scalar p.statement p.bbs
      p.first p.responses p.plugins p.acceptable profile messageHash GT HT (scalarWired n)
  · intro k n o
    dsimp only
    intro _ _
    let p := (layout n).retained
    exact preNonceVerifier_positions request (encodeNonce n) g1 tom _ p.scalar p.statement p.bbs
      p.first p.responses p.plugins p.acceptable o

end DeviceBinding.AcceptedTranscript
