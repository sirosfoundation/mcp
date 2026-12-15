-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnAvailability
import DeviceBinding.PSFourOwnSalt

/-! # One salt-compatible digest for all supported honest device keys -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    (n : PluginNonce) (r : Fin 6 → BLSScalar)
local notation "pts" => PS.commitments p.pg id (messages d) r
local notation "C" => localDevice (cfg := cfg) request domain pts p.pg 128 32 p.digest n
local notation "W" => deviceWitness (cfg := cfg) request domain p.pg 128 32 p.digest n (messages d) r d

open Star
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
local notation "A" => MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc
local notation "H" => PSFour.Address GT 6 6 0
local notation "S" => registered p
variable (after : PSDate.Holder 6 RawIssuerMessage → PluginNonce →
    OracleComp (ProverSpec (PSFour.Address GT 6 6 0)
      (MixedChallenge .sharedBit 4 cfg.reps cfg.bc)) (Setup.Packet (registered p)))
local notation "runPrefix" => HolderPorts.issuancePrefix S (rawMessages d) after e base

/-- Choose one abstract digest before the private device scalar, PS signing
draw, nonce distribution and PM policy. This is a consistency check for the
salt premise, without an assertion about a concrete hash implementation. -/
theorem oneDigest (params : Provision) :
    ∃ digest : ByteArray → BindingDigest,
      let q := {params with digest := digest}
      ∀ (key : {s : P256Scalar // s ≠ 0})
        (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
        (signer : {b : BlsG1 // b ≠ 0}) (nonce : ProbComp PluginNonce) (direct : Bool),
      let out := expose q key <$> live q key pair signer nonce direct
      (∃ v ∈ support out, Verifies q pair v) ∧
      Pr{let v ← out}[¬ Verifies q pair v] < (2 ^ 126 : ℝ≥0∞)⁻¹ := by
  obtain ⟨digest,good⟩ := consistent params
  refine ⟨digest,?_⟩
  intro q key pair signer nonce direct
  exact publicAvailability q key pair signer nonce direct (fun i _ => good i)

end DeviceBinding.PSFour.Typed.Six
