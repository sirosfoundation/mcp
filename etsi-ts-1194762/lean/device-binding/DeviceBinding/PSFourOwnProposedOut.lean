-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnProposal
import DeviceBinding.PSFourOwnSendWords

/-! # Suppress exactly the scalar proposals withheld by the real wallet -/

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
variable (w : PSDate.Holder 6 RawIssuerMessage) (direct : Bool)
theorem proposed_out (rec₁ : w.record = rawMessages d) (valid : (C₃).Valid e w) :
    eraseIfStopped <$> proposed p d n e w direct =ᵈ
      (tapes p direct >>= releaseBranch p d n e w) := by
  unfold proposed
  rw [map_bind]
  refine EvalDistEq.bind_right _ fun t => ?_
  refine EvalDistEq.trans ?_ (triple_branch p d n e w t rec₁ valid).symm
  rw [map_bind]
  by_cases k : (C₃).keep t.mask = true
  · rw [ite_eq_left k]
    refine EvalDistEq.bind_right _ fun b => ?_
    rw [Functor.map_map]
    refine ((fresh_at p n e w t).map _).trans ?_
    rw [ite_eq_left k,Functor.map_map]
    cases b
    · exact EvalDistEq.map_const (threeWords p n e w t) none
    · exact EvalDistEq.rfl
  · rw [ite_eq_right k]
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (deviceBit p d n t) _)
    refine EvalDistEq.bind_right _ fun b => ?_
    rw [Functor.map_map]
    refine ((fresh_at p n e w t).map _).trans ?_
    rw [ite_eq_right k,map_pure]
    cases b <;> exact EvalDistEq.rfl

end DeviceBinding.PSFour.Typed.Six
