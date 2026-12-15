-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnSampleFee
import DeviceBinding.PSFourOwnDispatchPublic
import DeviceBinding.PSFourOwnPublicThree

/-! # A four-entry simulator from public data for the PS-only fixture -/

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

local notation "C₃" => scalar p
variable (direct : Bool)

/-- One kernel accepts only a public PS key and the already sampled
nonce. Registration and the sampling policy are fixed in advance. -/
noncomputable def simulateFour : PublicWallet p GT :=
  fun pk i => publicThree p i e base direct pk >>= expand p i

theorem scalar_step
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (k : PS.Secret BLSScalar 6) (v : BLSScalarˣ) :
    let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
    (uncut p n e w direct >>= expand p n) =ᵈ
      simulateFour p e base direct (PS.publicKey p.base k) n :=
  (public_three_eq p d n e base direct gen k v).bind_left _

end DeviceBinding.PSFour.Typed.Six
