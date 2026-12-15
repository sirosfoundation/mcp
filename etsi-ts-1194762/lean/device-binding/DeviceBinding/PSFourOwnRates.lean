-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnCompleteRecovery
import DeviceBinding.MixedRates

/-! # Bound only the statistical charge in the issued PS experiment -/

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

private theorem ratio (a b : ℕ) (nz : 0 < b)
    (bound : a * 2^218 ≤ (2^90 + 1) * b) :
    (a : ℝ≥0∞) / b ≤ ((2 : ℝ≥0∞)^90 + 1) / 2^218 := by
  rw [ENNReal.div_le_iff (by positivity) (by finiteness),div_eq_mul_inv,
    mul_right_comm,← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness))]
  exact_mod_cast bound

/-- Charge the specific logical incompatibility fraction. This does
not estimate any reduction advantage or the physical hash model. -/
theorem four_rate (profile : Profile) :
    (fourEll profile 4 cfg.reps cfg.bc : ℝ≥0∞) /
        Fintype.card (MixedChallenge profile 4 cfg.reps cfg.bc) ≤
      ((2 : ℝ≥0∞)^90 + 1) / 2^218 := by
  apply ratio _ _ Fintype.card_pos
  have b := (recommendedFourSlotRates profile).2.2.le
  rw [one_mul] at b
  exact b

theorem charged_rate (direct : Bool) :
    maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ +
      ((44 * fourEll .sharedBit 4 cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card A) ≤
      (2 ^ 122 : ℝ≥0∞)⁻¹ := by
  rw [show (44 * fourEll .sharedBit 4 cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card A =
      44 * ((fourEll .sharedBit 4 cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card A) by
        rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc]]
  refine (add_le_add le_rfl (mul_le_mul_right (four_rate .sharedBit) 44)).trans ?_
  cases direct <;> simp only [maskCost,blsOrder,ite_true,Bool.false_eq_true,ite_false] <;>
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp <;>
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] <;>
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  all_goals norm_num [ENNReal.toReal_div,ENNReal.toReal_inv]

end DeviceBinding.PSFour.Typed.Six
