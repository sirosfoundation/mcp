-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnVisible

/-! # Availability after the public projection for both mask policies -/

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

theorem loss_tight (direct : Bool) : loss direct < (2 ^ 126 : ℝ≥0∞)⁻¹ := by
  have finite : maskCost direct ≠ ⊤ := by
    cases direct <;> norm_num [maskCost,blsOrder]
  have rest : 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ ≠ ⊤ := by finiteness
  unfold loss
  apply (ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr ⟨finite,rest⟩) (by finiteness)).mp
  rw [ENNReal.toReal_add finite rest]
  cases direct <;> norm_num [maskCost,blsOrder]

variable (nonce : ProbComp PluginNonce) (direct : Bool)
local notation "actualRun" => live p d e base nonce direct

/-- A nonempty set of honest visible packets, tested after erasing
the issuer state, log, device randomness and supplied replies. -/
theorem publicAvailability (salt : ∀ i ∈ support nonce, SaltBound p i) :
    (∃ v ∈ support (expose p d <$> actualRun), Verifies p e v) ∧
    Pr{let v ← expose p d <$> actualRun}[¬ Verifies p e v] < (2 ^ 126 : ℝ≥0∞)⁻¹ := by
  obtain ⟨u,hu,good⟩ := liveExists p d e base nonce direct salt
  refine ⟨⟨expose p d u,?_,visible_ok p d e u good⟩,
    lt_of_le_of_lt (visibleCompleteness p d e base nonce direct salt) (loss_tight direct)⟩
  rw [support_map]
  exact ⟨u,hu,rfl⟩

end DeviceBinding.PSFour.Typed.Six
