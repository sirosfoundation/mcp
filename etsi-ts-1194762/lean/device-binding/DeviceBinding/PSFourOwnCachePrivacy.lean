-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPhasePrivacy
import DeviceBinding.PSFourOwnPublicRetained

/-! # Public simulation and the actual unfiltered cache at the end of the wallet -/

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

open Socket.Credential.Session MeasureTheory
local notation "C₃" => scalar p
variable (nonce : ProbComp PluginNonce) (direct : Bool)
    (d' : {s : P256Scalar // s ≠ 0})
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
local notation "sim" => sampleRetained p e base nonce (simulateCache p e base direct)

include gen
theorem retainedSimulation :
    tv (retainedRun p d e base nonce direct) sim ≤ deviceLoss := by
  apply cache_fee
  intro i _ k v
  let : MeasurableSpace (WalletResult p GT) := ⊤
  let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
  have rec₁ : w.record = rawMessages d := by simp only [w,PSDate.Config.issuedHolder]
  refine (measureETVDist_congr EvalDistEq.rfl
    (scalar_cache_step p d i e base direct gen k v).symm).trans_le ?_
  exact phase_privacy p d i e w rec₁ direct

theorem retainedTwoDevices :
    tv (retainedRun p d e base nonce direct) (retainedRun p d' e base nonce direct) ≤
      deviceLoss + deviceLoss := by
  let : MeasurableSpace (Retained p GT) := ⊤
  exact (measureETVDist_triangle _ sim _).trans (add_le_add
    (retainedSimulation p d e base nonce direct gen)
    ((measureETVDist_comm _ _).trans_le (retainedSimulation p d' e base nonce direct gen)))

end DeviceBinding.PSFour.Typed.Six
