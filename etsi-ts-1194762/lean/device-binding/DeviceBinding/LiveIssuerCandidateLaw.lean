-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveIssuerCandidate

/-! # The external credential attack uses the authentication trial's nonce law -/
namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec Socket Star Signing.ReplayAuxiliary
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {G1 State Nonce B : Type} {L limbs : Nat} {I : Issuer BLSScalar G1 L}
variable [SampleableType Nonce]
local notation "Ports" => (unifSpec + SignSpec BLSScalar G1 L)

theorem enrolledPrelude_projection (k : I.K) (Q : P256Point) (positions : Fin limbs → Fin L) (values : List Nat)
    (before : I.PK → P256Point → OracleComp Ports State) (afterNonce : State → Nonce → OracleComp Ports B) :
    Prod.fst <$> (simulateQ (singleEnrollmentSignImpl I k positions values) (do
      let st ← before (I.pk k) Q
      let n ← embed (Aux := SignSpec BLSScalar G1 L) ($ᵗ Nonce : ProbComp Nonce)
      afterNonce st n)).run [] =
    ((preNonceDraw I k Q positions values before : ProbComp ((State × IssuedVectors L) × Nonce)) >>= fun z =>
      simulateQ (resolve (enrolledReply I k positions values)) (afterNonce z.1.1 z.2)) := by
  rw [externalCredential_output]
  simp only [simulateQ_bind, resolve_embed, preNonceDraw, bind_assoc, pure_bind]
  rw [← externalCredential_output (I := I) k positions values (before (I.pk k) Q) [], bind_map_left]

variable {Tom Out : Type} {coreCount : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable (pg : PedGens G1) (messageHash : ByteArray → P256Scalar) (GT HT : Tom)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Candidate" => (Fin L → BLSScalar) × G1 × BLSScalar

noncomputable def nativeCredentialTrial
    (secret : P256Scalar) (P : PreNonceProver profile limbs cfg.reps cfg.bc Out) (q : Nat) : ProbComp Candidate := do
  let layout := socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok v.core v.plugins
  let S := setting (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok
  let z ← Signing.deviceRun p256XModOrder p256Generator messageHash secret
    (Signing.signingExtract S layout.slot (Signing.decorateSignedMixed (keys v.codec v.scalar v.device)
      (P (secret • p256Generator))) (q + 4))
  pure (extractedCredential (profile := profile) pg messageHash GT HT v z.1)

theorem acrossNonceCandidate_projection (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (secret : P256Scalar) (before : I.PK → P256Point → OracleComp Ports State)
    (client : State → Nonce → I.PK → LiveNativeProver profile limbs cfg.reps cfg.bc G1 Out L)
    (k : I.K) (q : Nat) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (positions : Fin limbs → Fin L) :
    let Q := secret • p256Generator
    let values := registeredLimbs cfg.bx width Q
    Prod.fst <$> (simulateQ (singleEnrollmentSignImpl I k positions values)
      (acrossNonceCandidate pg messageHash GT HT verifier secret before client (I.pk k) q)).run [] =
    ((preNonceDraw I k Q positions values before : ProbComp ((State × IssuedVectors L) × Nonce)) >>= fun z =>
       nativeCredentialTrial pg messageHash GT HT (verifier z.2) secret
         (compiledLiveProver (cfg := cfg) k width positions (client z.1.1 z.2)) q) := by
  intro Q values
  unfold acrossNonceCandidate
  rw [enrolledPrelude_projection]
  apply bind_congr
  intro z
  simp only [simulateQ_bind, simulateQ_pure, nativeCredentialTrial]
  rw [openCredentialExtract_resolve pg messageHash GT HT (verifier z.2) k secret width positions]

end DeviceBinding.CanonicalFourSlot
