-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnSelection

/-! # Public simulation after randomized enrollment under the generated PS issuer -/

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
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "X" => Setup.pair (profile := Profile.sharedBit) S e

variable (choose : PickDevice) (nonce : ProbComp PluginNonce) (direct : Bool)
open Socket.Credential.Session MeasureTheory

variable (gen : Function.Surjective fun a : BLSScalar => a • base.val)
local notation "sim" => sampleRetained p e base nonce (simulateCache p e base direct)

include gen
theorem selectedSimulation :
    tv (selectedRun p e base choose nonce direct) sim ≤ deviceLoss := by
  let : MeasurableSpace (Retained p GT) := ⊤
  rw [selected_law]
  unfold sampleRetained
  refine mix_tv _ _ _ fun k => ?_
  refine (measureETVDist_congr EvalDistEq.rfl
    (EvalDistEq.bind_const (choose (PS.publicKey p.base k)) _).symm).trans_le ?_
  refine mix_tv _ _ _ fun a => ?_
  refine (measureETVDist_congr EvalDistEq.rfl (EvalDistEq.bind_const ((J).draw k) _).symm).trans_le ?_
  refine mix_tv _ _ _ fun v => ?_
  refine mix_tv _ _ _ fun i => ?_
  let : MeasurableSpace (WalletResult p GT) := ⊤
  let w := (C₃).toConfig.issuedHolder base (rawMessages a) k v
  have rec₁ : w.record = rawMessages a := by simp only [w,PSDate.Config.issuedHolder]
  refine (postprocess ((simulateQ roImpl (phase p a i e w direct)).run (fun _ => none))
    (simulateCache p e base direct (PS.publicKey p.base k) i)
    (fun z => pure (PS.publicKey p.base k,i,z))).trans ?_
  refine (measureETVDist_congr EvalDistEq.rfl
    (scalar_cache_step p a i e base direct gen k v).symm).trans_le ?_
  exact phase_privacy p a i e w rec₁ direct

theorem selectedTwo (other : PickDevice) :
    tv (selectedRun p e base choose nonce direct)
       (selectedRun p e base other nonce direct) ≤ deviceLoss + deviceLoss := by
  let : MeasurableSpace (Retained p GT) := ⊤
  exact (measureETVDist_triangle _ sim _).trans (add_le_add
    (selectedSimulation p e base choose nonce direct gen)
    ((measureETVDist_comm _ _).trans_le (selectedSimulation p e base other nonce direct gen)))

end DeviceBinding.PSFour.Typed.Six
