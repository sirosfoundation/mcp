-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveIssuerNativeExtract

/-! # A BBS forgery candidate from the same prelude and positional replays

The reduction samples the presentation nonce after pre-issuance, runs its
own randomized device, and returns the signature selected by the BBS entry
of the retained transcript pair. Its only BBS interfaces are the public
key and the challenger's signing oracle, filtered to the registered device.
-/

namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec Socket Star Signing.ReplayAuxiliary
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (messageHash : ByteArray → P256Scalar) (GT HT : Tom)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Output" => Out × (Fin 4 → MixedChallenge profile limbs cfg.reps cfg.bc)
local notation "RawPair" => Option ((Output × Signing.Log P256Scalar ByteArray) × ReplayProofAt v.codec v.scalar profile)
local notation "Candidate" => (Fin L → BLSScalar) × G1 × BLSScalar
local notation "Ports" => (unifSpec + SignSpec BLSScalar G1 L)
local notation "X" => socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok v.core v.plugins

noncomputable def extractedCredential : RawPair → Candidate
  | some (o, replay) => match (X).coreRes o.1 (replay 0) with
    | .sig _ m A e => (m,A,e)
    | _ => (0,0,0)
  | none => (0,0,0)

theorem extractedCredential_sig (o : Output) (log : Signing.Log P256Scalar ByteArray)
    (replay : ReplayProofAt v.codec v.scalar profile) {ops m A e}
    (h : (X).coreRes o (replay 0) = .sig ops m A e) :
    extractedCredential (profile := profile) pg messageHash GT HT v (some ((o,log),replay)) = (m,A,e) := by
  simp only [extractedCredential, h]

variable [SampleableType Nonce]
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
variable (secret : P256Scalar)
variable (client : State → Nonce → I.PK → LiveNativeProver profile limbs cfg.reps cfg.bc G1 Out L)

noncomputable def acrossNonceCandidate
    (pre : I.PK → P256Point → OracleComp Ports State)
    (client : State → Nonce → I.PK → LiveNativeProver profile limbs cfg.reps cfg.bc G1 Out L) (pk : I.PK) (q : Nat) : OracleComp Ports Candidate := do
  let st ← pre pk (secret • p256Generator)
  let n ← Signing.ReplayAuxiliary.embed (Aux := SignSpec BLSScalar G1 L) ($ᵗ Nonce : ProbComp Nonce)
  let z ← openCredentialExtract (profile := profile) pg messageHash GT HT (verifier n) pk secret (client st n) q
  pure (extractedCredential (profile := profile) pg messageHash GT HT (verifier n) z.1)

/-- The ordinary BBS challenger runs the actual four-slot program, including
every credential request in pre-issuance and in the rewinds. -/
theorem acrossNonceCandidate_forge
    (pre : I.PK → P256Point → OracleComp Ports State) (sg : SigGens G1 L) (q : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (positions : Fin limbs → Fin L) :
    let values := registeredLimbs cfg.bx width (secret • p256Generator)
    let R := fun pk => acrossNonceCandidate pg messageHash GT HT verifier secret pre client pk q
    Pr{let z ← (do
      let k ← I.keyGen
      let (out, _) ← (simulateQ (singleEnrollmentSignImpl I k positions values) (R (I.pk k))).run []
      pure (k, out))}[
      SigEq sg (I.dom (I.pk z.1)) (I.sk z.1) z.2.1 z.2.2.1 z.2.2.2 ∧
        OffPolicy (I := I) z.1 positions values (I.dom (I.pk z.1)) z.2.1] ≤
      Pr{let b ← (forgeExp I sg (fun pk => simulateQ (forwardEnrollment positions values) (R pk)))}[b = true] := by
  intro values R
  exact enrolledOffPolicyForge_le positions I sg (fun _ => values) R

end DeviceBinding.CanonicalFourSlot
