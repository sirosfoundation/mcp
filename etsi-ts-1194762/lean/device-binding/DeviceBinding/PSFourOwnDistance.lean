-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnSuppress
import Socket.Credential.SuppressionDistance

/-! # Exact sampler distance on the honest visible PS four-entry result -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 420000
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

open Credential.Session MeasureTheory

variable (nonce : ProbComp PluginNonce)
local notation "active" => expose p d <$> live p d e base nonce true
local notation "usual" => expose p d <$> live p d e base nonce false

theorem visible_distance :
    tv (active) (usual) =
      (blsOrder : ℝ≥0∞)⁻¹ * Pr{let v ← (active)}[v.2.2 ≠ none] := by
  let : MeasurableSpace (Visible p GT) := ⊤
  have law : suppress ($ᵗ BLSScalar) (· = 0) (active) (noPacket p) =ᵈ (usual) := by
    refine EvalDistEq.trans ?_ (standard_visible p d e base nonce)
    simp only [suppress,withMaskCoin,map_bind,map_pure,applyMask]
    exact EvalDistEq.rfl
  have fixed (v : Visible p GT) (h : ¬ v.2.2 ≠ none) : noPacket p v = v := by
    obtain ⟨pk,i,o⟩ := v
    have eq : o = none := not_not.mp h
    subst o
    rfl
  unfold tv
  rw [measureETVDist_congr EvalDistEq.rfl law.symm]
  simpa only [tv,PMDirect.single_zero,ZMod.card] using
    suppression_distance ($ᵗ BLSScalar) (· = 0) (active) (fun v : Visible p GT => v.2.2 ≠ none)
      (noPacket p) (fun _ => not_not.mpr rfl) fixed

theorem visible_distance_ok (salt : ∀ i ∈ support nonce, SaltBound p i) :
    tv (active) (usual) =
      (blsOrder : ℝ≥0∞)⁻¹ * Pr{let v ← (active)}[Verifies p e v] := by
  rw [visible_distance p d e base nonce,prEvent_map,prEvent_map]
  apply congrArg
  apply prEvent_congr_of_support
  intro u hu
  rw [verify_iff p d e base nonce true salt hu,
    (liveFour p d e base nonce true salt).2.1 u hu]
  simp [expose]

end DeviceBinding.PSFour.Typed.Six
