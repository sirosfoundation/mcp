-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnObserved
import DeviceBinding.PSFourOwnDeviceFields

/-! # The exact projected release experiment, retaining both stop causes -/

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
variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (scalar p).Tape)
    (rec₁ : w.record = rawMessages d)
include rec₁ in
theorem field_branch :
    fieldBranch p d n e w t =ᵈ
      (if (C₃).keep t.mask then deviceBit p d n t >>= sendFields p n w t
       else (pure none : ProbComp (Option PredicateView))) := by
  unfold fieldBranch gated
  by_cases k : (C₃).keep t.mask = true
  · simp only [k,ite_true,tryDevice,deviceBit,bind_map_left]
    exact EvalDistEq.bind_congr_of_support _ fun z hz => device_branch p d n e w t rec₁ z hz
  · simp only [k,post]
    exact EvalDistEq.rfl

theorem mask_branch (no : (C₃).keep t.mask ≠ true) :
    fieldBranch p d n e w t = pure none := by
  simp [fieldBranch,gated,no,post]

end DeviceBinding.PSFour.Typed.Six
