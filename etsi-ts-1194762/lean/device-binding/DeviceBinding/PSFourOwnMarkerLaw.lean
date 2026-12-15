-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnSnapshotLaw

/-! # The extra rejected marker does not bias the actual wallet cache -/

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

variable (dummy : (registered p).Packet) (direct : Bool)
    {Ns : Type} (embed : Ns → PluginNonce) [SampleableType Ns]
local notation "adv" => registeredClient p d e dummy direct embed
local notation "ad" => Decoration.client (Setup.keys S e) adv
local notation "X" => Setup.pair (profile := Profile.sharedBit) S e
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "raw" => Decoration.play X J (Setup.keys S e) adv
local notation "encN" => (fun i => Subtype.val (embed i))

variable (otherDummy : (registered p).Packet)

/-- The marker may affect reduction costs and the post-verifier
cache. It has no effect on the original optional wallet or any
prior lookup, jointly with the real nonce and successful log. -/
theorem marker_independent :
    withSnapshot p d e base dummy direct embed =ᵈ
      withSnapshot p d e base otherDummy direct embed :=
  (snapshot_law p d e base dummy direct embed).trans
    (snapshot_law p d e base otherDummy direct embed).symm

theorem verifier_independent :
    (observeGame p embed <$> raw) =ᵈ
      observeGame p embed <$> Decoration.play X J ((S).keys e)
        (registeredClient p d e otherDummy direct embed) := by
  rw [← snapshot_forget,← snapshot_forget]
  exact EvalDistEq.map (marker_independent p d e base dummy direct embed otherDummy) Prod.fst

end DeviceBinding.PSFour.Typed.Six
