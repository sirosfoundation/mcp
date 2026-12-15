-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnFieldBranch
import DeviceBinding.PSFourOwnReleaseBit
import DeviceBinding.PSFourOwnDecision

/-! # At matched openings, only the public stop decision costs distance -/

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

open Socket.Credential.Session MeasureTheory
local notation "leftF" => fieldBranch p d n e w t
local notation "rightF" => fieldBranch p d' n e w' (replaceTape t)

include rec₁ rec₂ key in
theorem branch_exact :
    tv leftF rightF = if (C₃).keep t.mask then
      tv (deviceBit p d n t) (deviceBit p d' n (replaceTape t)) else 0 := by
  let : MeasurableSpace (Option PredicateView) := ⊤
  refine (measureETVDist_congr (field_branch p d n e w t rec₁)
    (field_branch p d' n e w' (replaceTape t) rec₂)).trans ?_
  have eq : (replaceTape t).mask = t.mask := rfl
  rw [same_send p d n d' w w' rec₁ rec₂ key t,eq]
  split
  · exact exact_at_tape p n w t _ _
  · exact measureETVDist_self _

include rec₁ rec₂ key in
theorem branch_fee (salt : SaltBound p n) :
    tv leftF rightF ≤ 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  rw [branch_exact p d n e d' w w' rec₁ rec₂ key t]
  split
  · rw [← exact_at_tape p n w t]
    exact decision_tv _ _ _ (device_fee p d n t salt) (device_fee p d' n (replaceTape t) salt) _
  · exact zero_le

end DeviceBinding.PSFour.Typed.Six
