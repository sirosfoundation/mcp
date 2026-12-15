-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPublicDevice

/-! # Evaluate the native statistical loss of this shared-bit configuration -/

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

/-- Arithmetic for this fixed typed fixture only. This is a statistical
distance for a logical experiment, not a primitive security estimate. -/
theorem deviceLoss_eq :
    deviceLoss = 496 * (tomOrder : ℝ≥0∞)⁻¹ +
      (128 * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
       128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))) := by
  unfold deviceLoss candidateCollisionLoss localSimulationLoss
  rw [← Finset.sum_mul]
  have h : ∑ j ∈ Finset.range 32, (j : ℝ≥0∞) = 496 := by
    norm_num [Finset.sum_range_succ]
  rw [h]
  norm_num

theorem deviceLoss_le : deviceLoss ≤ (2 ^ 245 : ℝ≥0∞)⁻¹ := by
  rw [deviceLoss_eq]
  have ha : 496 * (tomOrder : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.mpr (by norm_num [tomOrder]))
  have hb : (128 : ℝ≥0∞) * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) ≠ ∞ :=
    ENNReal.mul_ne_top (by finiteness) (ENNReal.div_ne_top (by finiteness) (by norm_num [p256Order]))
  have hc : (128 : ℝ≥0∞) * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞)) ≠ ∞ :=
    ENNReal.mul_ne_top (by finiteness) (ENNReal.div_ne_top (by finiteness) (by norm_num [p256Order]))
  have bc := ENNReal.add_ne_top.mpr ⟨hb,hc⟩
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨ha,bc⟩) (by finiteness)).mp
  rw [ENNReal.toReal_add ha bc,ENNReal.toReal_add hb hc]
  norm_num [p256Order,tomOrder,ENNReal.toReal_div]

end DeviceBinding.PSFour.Typed.Six
