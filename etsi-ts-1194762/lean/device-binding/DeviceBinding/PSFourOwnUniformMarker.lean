-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnUniformLive
import DeviceBinding.PSFourOwnMarker

/-! # One filler for the full registered nonce space chosen before the issuer sample -/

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

local notation "coins" => (issuedNonce <$> ($ᵗ Fin (2^256) : ProbComp _))

include base in
theorem uniform_marker (small : FourWalletRetry.SmallSaltFibres p.digest) :
    ∃ dummy : (S).Packet, ∀ (i : Fin (2^256)) (a : Fin 4 → A)
      (k : PS.Secret BLSScalar 6) (log : List (Fin 6 → RawIssuerMessage)),
      unmark p (issuedNonce i) (sentinel p (issuedNonce i) dummy,a) = none ∧
      ¬ (S).AcceptsPacket (profile := .sharedBit) e Subtype.val
        (k,log,issuedNonce i,sentinel p (issuedNonce i) dummy,a) := by
  obtain ⟨marker⟩ := uniform_padding p e base small
  exact ⟨marker,fun i a k log => ⟨abort_marker p (issuedNonce i) marker a,
    marker_rejected p (issuedNonce i) e marker a k log⟩⟩

end DeviceBinding.PSFour.Typed.Six
