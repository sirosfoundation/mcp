-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnObserved

/-! # The issuer key and nonce remain on the actual abort projection -/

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

omit [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem observation_shape (u : Transcript p d GT) :
    let v := observeFields p (expose p d u)
    v.1 = PS.publicKey p.base u.1.1.1 ∧ v.2.1 = u.1.2.1 ∧
    v.2.2 = u.2.map (fields p (GT := GT)) := by
  refine ⟨rfl,rfl,?_⟩
  simp only [observeFields,expose,Option.map_map]
  rfl

theorem observation_stop (salt : ∀ i ∈ support nonce, SaltBound p i)
    {u : Transcript p d GT} (hu : u ∈ support actualRun) :
    (observeFields p (expose p d u)).2.2 ≠ none ↔ Verifies p e (expose p d u) := by
  rw [(observation_shape p d u).2.2,verify_iff p d e base nonce direct salt hu,
    (liveFour p d e base nonce direct salt).2.1 u hu]
  cases u.2 <;> simp

theorem stopped_le (salt : ∀ i ∈ support nonce, SaltBound p i) :
    Pr{let v ← observed p d e base nonce direct}[v.2.2 = none] ≤
      maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  have B := visibleCompleteness p d e base nonce direct salt
  unfold observed
  rw [prEvent_map,prEvent_map]
  rw [prEvent_map] at B
  refine Eq.trans_le ?_ B
  apply prEvent_congr_of_support
  intro u hu
  rw [← observation_stop p d e base nonce direct salt hu]
  exact not_not.symm

end DeviceBinding.PSFour.Typed.Six
