-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnOriginalEvent
import DeviceBinding.PSFourOwnEndpoint

/-! # Relate acceptance of the full submitted response to successful honest release -/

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

variable (nonce : ProbComp PluginNonce) (direct : Bool)
local notation "actualRun" => live p d e base nonce direct

/-- Acceptance of the response tuple from the live wallet is exactly
successful release, even when the ordinary PM draw can abort. -/
theorem submitted_iff (salt : ∀ i ∈ support nonce, SaltBound p i)
    (u : Transcript p d GT) (hu : u ∈ support actualRun) :
    accepted p e (savedPacket p d u) ↔ Successful p d e u := by
  refine ⟨fun h => ?_,successful_accepted p d e u⟩
  apply ((liveFour p d e base nonce direct salt).2.1 u hu).mpr
  intro eq
  simp only [savedPacket,eq,Option.map_none,accepted] at h

theorem honest_failure (salt : ∀ i ∈ support nonce, SaltBound p i) :
    Pr{let x ← savedPacket p d <$> actualRun}[¬ accepted p e x] ≤
      maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  rw [prEvent_map]
  refine Eq.trans_le ?_ (liveFour p d e base nonce direct salt).2.2.2
  apply prEvent_congr_of_support
  exact fun u hu => not_congr (submitted_iff p d e base nonce direct salt u hu)

end DeviceBinding.PSFour.Typed.Six
