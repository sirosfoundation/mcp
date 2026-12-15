-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnUncut
import DeviceBinding.PSFourOwnCoinCancel

/-! # The same full scalar marginal for matching public inputs under either sampler -/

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
variable (w w' : PSDate.Holder 6 RawIssuerMessage) (direct : Bool)
omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem uncut_same
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (ok : (C₃).Valid e w) (ok' : (C₃).Valid e w')
    (pub : (C₃).publish w n = (C₃).publish w' n) :
    uncut p n e w direct =ᵈ uncut p n e w' direct := by
  have usual : uncut p n e w false =ᵈ uncut p n e w' false := by
    refine ((C₃).boundPrivacy e w n (hashVector p) p.cyclic base.val gen ok).trans ?_
    rw [pub]
    exact ((C₃).boundPrivacy e w' n (hashVector p) p.cyclic base.val gen ok').symm
  cases direct with
  | false => exact usual
  | true =>
    apply cancel_mask_coin none
    exact (uncut_mixture p n e w).symm.trans (usual.trans (uncut_mixture p n e w'))

end DeviceBinding.PSFour.Typed.Six
