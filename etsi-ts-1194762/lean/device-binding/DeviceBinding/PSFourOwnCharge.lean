-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnDeviceFields
import DeviceBinding.PSFourOwnMovedFresh

/-! # Bound the actual release decision at the fixed commitment tape -/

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
variable (d' : {s : P256Scalar // s ≠ 0})
    (w w' : PSDate.Holder 6 RawIssuerMessage)
    (rec₁ : w.record = rawMessages d) (rec₂ : w'.record = rawMessages d')
    (key : w'.key = w.key)
local notation "replaceTape" => moveTape p (deltaBlind p d d')
variable (t : (scalar p).Tape)

theorem device_fee (salt : SaltBound p n) :
    Pr{let b ← deviceBit p d n t}[b = false] ≤ 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  unfold deviceBit
  rw [prEvent_map]
  refine Eq.trans_le ?_ (device_abort_le p d n t.two.opening salt (fun _ => none))
  apply prEvent_congr
  intro z
  simp

include rec₁ rec₂ key in
theorem same_send :
    sendFields p n w' (replaceTape t) = sendFields p n w t := by
  funext b
  unfold sendFields
  rw [moved_fresh p d n d' w w' rec₁ rec₂ key t]

theorem sent_or_none (b : Bool) :
    Option.isSome <$> sendFields p n w t b =ᵈ (pure b : ProbComp Bool) := by
  cases b
  · simp only [sendFields,Bool.false_eq_true,ite_false,map_pure]
    exact EvalDistEq.rfl
  · simp only [sendFields,ite_true,Functor.map_map]
    rw [map_eq_bind_pure_comp]
    exact EvalDistEq.bind_const (freshFields p n w t) (pure true : ProbComp Bool)

end DeviceBinding.PSFour.Typed.Six
