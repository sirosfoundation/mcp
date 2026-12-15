-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnWords

import DeviceBinding.G1DevicePrivacy

/-! # Simulate the device and its complete cache using only the public commitments -/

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
noncomputable def deviceLoss : ℝ≥0∞ :=
  candidateCollisionLoss 32 + localSimulationLoss 128

variable (points : Fin 6 → BlsG1)
local notation "ctx" => localDevice (cfg := cfg) request domain points p.pg 128 32 p.digest n
abbrev PublicAttempt := Output BlsG1 TomPoint Key cfg (ctx).stmt.commitments.length
  (Reply (ctx).stmt.commitments.length)

noncomputable def simulatedDevice : ProbComp (PublicAttempt p n points) :=
  simMixed registeredDevicePointEncoding ctx (fun _ => none)

/-- The simulator uses just the provision, nonce and commitments,
including the context, salt framing and fallback fixed by localDevice. -/
theorem device_to_public :
    tv (device p d n r) (simulatedDevice p n pts) ≤ deviceLoss := by
  have ht : (C).HT ≠ 0 := tomHT_ne_zero
  have pos : 0 < (C).stmt.commitments.length * cfg.reps := by
    rw [count (cfg := cfg) request domain pts p.pg 128 32 p.digest n]
    decide
  exact realMixed_simMixed_tv registeredDevicePointEncoding C W
    (admitsDevice p d n r) ht pos (fun _ => none) (fun _ => rfl)

end DeviceBinding.PSFour.Typed.Six
