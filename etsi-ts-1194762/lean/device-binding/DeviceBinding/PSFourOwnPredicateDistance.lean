-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnFieldTV
import DeviceBinding.PSFourOwnAverage

/-! # Distance for the actual unfiltered predicate view with a changed device -/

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
variable (nonce : ProbComp PluginNonce) (direct : Bool)
    (d' : {s : P256Scalar // s ≠ 0})

/-- The issued holder may change its device. Both actual wallets
retain the issuer public key and nonce even if they stop. The same
public PM sampler is used on both sides. Only the two native scalar
predicate proofs are observed alongside the visible context. -/
theorem predicate_distance (salt : ∀ i ∈ support nonce, SaltBound p i) :
    tv (observed p d e base nonce direct) (observed p d' e base nonce direct) ≤
      3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  apply observed_fee p d e base nonce direct d'
  intro i hi w w' rec₁ rec₂ key
  let : MeasurableSpace (Option PredicateView) := ⊤
  have law := (move_tape_law p (deltaBlind p d d') direct).bind_left
    (fieldBranch p d' i e w')
  rw [bind_map_left] at law
  refine (measureETVDist_congr EvalDistEq.rfl law.symm).trans_le ?_
  exact mix_tv _ _ _ (fun t => branch_fee p d i e d' w w' rec₁ rec₂ key t (salt i hi))

/-- The decision to withhold a presentation remains measurable from the
projected view. This is a lower bound before any conditioning. -/
theorem abort_lower :
    ENNReal.absDiff (Pr{let v ← observed p d e base nonce direct}[v.2.2 = none])
      (Pr{let v ← observed p d' e base nonce direct}[v.2.2 = none]) ≤
    tv (observed p d e base nonce direct) (observed p d' e base nonce direct) := by
  let : MeasurableSpace Observed := ⊤
  rw [prEvent_eq_evalDist_of_discrete,prEvent_eq_evalDist_of_discrete]
  exact measure_absDiff_apply_le_measureETVDist _ _ MeasurableSet.of_discrete

end DeviceBinding.PSFour.Typed.Six
