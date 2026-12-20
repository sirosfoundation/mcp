-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnMixture
import DeviceBinding.PSFourOwnVisible

/-! # Account for the mask before the PS native device trial on the full joint law -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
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

variable (nonce : ProbComp PluginNonce)
local notation "preIssue" => issue p e base (rawMessages d)

/-- Keep the very same sampled key, successful log and nonce on the
early stop. No device program has been called in this branch. -/
noncomputable def beforeDevice : ProbComp (Transcript p d GT) := do
  let x ← preIssue
  let i ← nonce
  pure ((x,⟨i,none⟩),none)

private theorem push_draw {X Y : Type} (a : ProbComp X) (stop next : X → ProbComp Y)
    (act : X → ProbComp Y)
    (h : ∀ x, act x =ᵈ (do
      let z ← $ᵗ BLSScalar
      if z = 0 then stop x else next x)) :
    a >>= act =ᵈ (do
      let z ← $ᵗ BLSScalar
      if z = 0 then a >>= stop else a >>= next) := by
  refine (EvalDistEq.bind_right a h).trans ?_
  refine (EvalDistEq.bind_bind_swap _ _
    (fun x z => if z = (0 : BLSScalar) then stop x else next x)).trans ?_
  refine EvalDistEq.bind_right _ fun z => ?_
  by_cases hz : z = 0
  · simp only [hz,ite_true]
    exact EvalDistEq.rfl
  · simp only [ite_eq_right hz]
    exact EvalDistEq.rfl

theorem live_mixture :
    live p d e base nonce false =ᵈ (do
      let z ← $ᵗ BLSScalar
      if z = 0 then beforeDevice p d e base nonce else live p d e base nonce true) := by
  unfold live staged beforeDevice
  simp only [bind_assoc, bind_map_left]
  refine push_draw _ _ _ _ fun x => ?_
  refine push_draw _ _ _ _ fun i => ?_
  have step := mask_mixture p d i
  refine (EvalDistEq.bind_left step _).trans ?_
  simp only [PMDirect.mix,bind_assoc]
  refine EvalDistEq.bind_right _ fun z => ?_
  by_cases hz : z = 0
  · simp only [hz,ite_true,pure_bind,Option.map_none,submit,map_pure]
    exact EvalDistEq.rfl
  · simp only [ite_eq_right hz]
    exact EvalDistEq.rfl

end DeviceBinding.PSFour.Typed.Six
