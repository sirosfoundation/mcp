-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnFieldStop
import DeviceBinding.PSFourOwnDistance

/-! # Exactly what a public mask policy change reveals in the projected law -/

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
variable (nonce : ProbComp PluginNonce)
local notation "active" => observed p d e base nonce true
local notation "usual" => observed p d e base nonce false

def eraseFields (v : Observed) : Observed := (v.1,v.2.1,none)

/-- Comparing different choices of sampler is a distinct experiment.
Hiding the authentication and device proofs does not hide a change
in release probability. -/
theorem predicate_sampler_distance :
    tv active usual = (blsOrder : ℝ≥0∞)⁻¹ * Pr{let v ← active}[v.2.2 ≠ none] := by
  let : MeasurableSpace Observed := ⊤
  have law : suppress ($ᵗ BLSScalar) (· = 0) active eraseFields =ᵈ usual := by
    refine EvalDistEq.trans ?_ ((standard_visible p d e base nonce).map (observeFields p))
    simp only [suppress,withMaskCoin,observed,map_bind,map_pure,bind_map_left]
    refine EvalDistEq.bind_right _ fun a => ?_
    refine EvalDistEq.bind_right _ fun v => ?_
    by_cases h : a = 0
    · simp only [applyMask,h,ite_true]
      exact EvalDistEq.rfl
    · simp only [applyMask,ite_eq_right h]
      exact EvalDistEq.rfl
  have fixed (v : Observed) (h : ¬ v.2.2 ≠ none) : eraseFields v = v := by
    obtain ⟨pk,i,o⟩ := v
    have eq : o = none := not_not.mp h
    subst o
    rfl
  unfold tv
  rw [measureETVDist_congr EvalDistEq.rfl law.symm]
  simpa only [tv,PMDirect.single_zero,ZMod.card] using
    suppression_distance ($ᵗ BLSScalar) (· = 0) active (fun v : Observed => v.2.2 ≠ none)
      eraseFields (fun _ => not_not.mpr rfl) fixed

end DeviceBinding.PSFour.Typed.Six
