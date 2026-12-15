-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnSubmitted

/-! # Price joint failure of honest verification and recovery without conditioning -/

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

private theorem release_union {Y : Type} (P : ProbComp Y)
    (test : Y → Prop) (pass : Y → Prop)
    (ε δ : ℝ≥0∞)
    (failure : Pr{let z ← P}[¬ test z] ≤ ε)
    (miss : Pr{let z ← P}[test z ∧ ¬ pass z] ≤ δ) :
    Pr{let z ← P}[¬ (test z ∧ pass z)] ≤ ε + δ := by
  refine le_trans (prEvent_mono P _ (fun z => ¬ test z ∨ (test z ∧ ¬ pass z)) ?_) ?_
  · intro z hz
    by_cases h : test z
    · exact .inr ⟨h,fun hp => hz ⟨h,hp⟩⟩
    exact .inl h
  · exact (prEvent_or_le _ _ _).trans (add_le_add failure miss)

theorem issued_union {Y : Type} (prog : ProbComp Y) (read : Y → Export p)
    (pass : Y → Prop) (δ : ℝ≥0∞)
    (salt : ∀ i ∈ support nonce, SaltBound p i)
    (law : read <$> prog =ᵈ savedPacket p d <$> live p d e base nonce direct)
    (miss : Pr{let z ← prog}[accepted p e (read z) ∧ ¬ pass z] ≤ δ) :
    Pr{let z ← prog}[¬ (accepted p e (read z) ∧ pass z)] ≤
      maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ + δ := by
  refine release_union prog (fun z => accepted p e (read z)) pass _ δ ?_ miss
  have bound := honest_failure p d e base nonce direct salt
  rw [← law.prEvent_eq (fun z => ¬ accepted p e z),prEvent_map] at bound
  exact bound

end DeviceBinding.PSFour.Typed.Six
