-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnBoth
import DeviceBinding.FourWalletRecovery

/-! # Use the very same 32-byte nonce encoding as the registered experiment -/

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

/-- Use exactly the 32-octet challenge of the registered BBS experiment. -/
def issuedNonce (j : Fin (2^256)) : PluginNonce :=
  sameNonce ⟨recoveryNonce j,recoveryNonce_size j⟩

theorem issued_bytes (j : Fin (2^256)) :
    bytes (issuedNonce j).val = recoveryNonce j := bytes_octets _

theorem issued_inj : Function.Injective (fun i => (issuedNonce i).val) := by
  intro i j h
  apply recoveryNonce_injective
  rw [← issued_bytes,← issued_bytes,show (issuedNonce i).val = (issuedNonce j).val from h]

theorem issued_onto (n : Nonce) : ∃! j, issuedNonce j = sameNonce n := by
  obtain ⟨j,h⟩ := recoveryNonce_covers n
  have eq : issuedNonce j = sameNonce n := by
    exact congrArg sameNonce (Subtype.ext h)
  exact ⟨j,eq,fun i hi => issued_inj (congrArg Subtype.val (hi.trans eq.symm))⟩

end DeviceBinding.PSFour.Typed.Six
