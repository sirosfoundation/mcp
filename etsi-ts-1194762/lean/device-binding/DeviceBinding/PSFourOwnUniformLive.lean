-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnUniformNonce
import DeviceBinding.PSFourOwnPadding

/-! # Availability with an actual uniform nonce and no prior holder or packet -/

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

theorem uniform_salt (small : FourWalletRetry.SmallSaltFibres p.digest) :
    ∀ i ∈ support coins, SaltBound p i :=
  fun i _ => salt_of_small p small i

/- The witness for the filler is chosen before quantifying the actual
credential and policy. No accepted record is supplied as a hypothesis. -/
include e base in
theorem uniform_padding (small : FourWalletRetry.SmallSaltFibres p.digest) :
    Nonempty (registered p).Packet :=
  padding_exists p (issuedNonce 0) e base (salt_of_small p small _)

theorem uniform_public (small : FourWalletRetry.SmallSaltFibres p.digest) (direct : Bool) :
    (∃ v ∈ support (expose p d <$> live p d e base coins direct), Verifies p e v) ∧
    Pr{let v ← expose p d <$> live p d e base coins direct}[¬ Verifies p e v] <
      (2 ^ 126 : ℝ≥0∞)⁻¹ :=
  publicAvailability p d e base coins direct (uniform_salt p small)

end DeviceBinding.PSFour.Typed.Six
