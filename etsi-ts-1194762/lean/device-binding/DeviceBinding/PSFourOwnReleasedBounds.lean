-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnLivePrivacy

/-! # Explicit statistical allowances for the typed four-entry release -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 540000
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

open Socket.Credential.Session
variable (nonce : ProbComp PluginNonce) (direct : Bool)
    (d' : {s : P256Scalar // s ≠ 0})
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
local notation "sim" => sampleVisible p e base nonce (simulateFour p e base direct)

theorem twice_deviceLoss : deviceLoss + deviceLoss ≤ (2 ^ 244 : ℝ≥0∞)⁻¹ := by
  refine (add_le_add deviceLoss_le deviceLoss_le).trans ?_
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

/- Single-run probabilities in the typed logical model, for the honest
registered client. These distances say nothing about execution time. -/
include gen in
theorem released_full_bounds :
    tv (expose p d <$> live p d e base nonce direct) sim ≤ (2 ^ 245 : ℝ≥0∞)⁻¹ ∧
    tv (expose p d <$> live p d e base nonce direct)
      (expose p d' <$> live p d' e base nonce direct) ≤ (2 ^ 244 : ℝ≥0∞)⁻¹ :=
  ⟨(liveSimulation p d e base nonce direct gen).trans deviceLoss_le,
    (liveTwoDevices p d e base nonce direct d' gen).trans twice_deviceLoss⟩

end DeviceBinding.PSFour.Typed.Six
