-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnUnion
import DeviceBinding.PSFourOwnRecoveredCap

/-! # A bounded issued PS program with a single cutoff charge -/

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

variable (dummy : (registered p).Packet) (direct : Bool)
    {Ns : Type} (embed : Ns → PluginNonce) [SampleableType Ns]
local notation "adv" => registeredClient p d e dummy direct embed
local notation "ad" => Decoration.client (Setup.keys S e) adv
local notation "X" => Setup.pair (profile := Profile.sharedBit) S e
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "raw" => Decoration.play X J (Setup.keys S e) adv
local notation "encN" => (fun i => Subtype.val (embed i))

variable [Fintype Ns]
theorem completeCapped (cut : ℕ) (inj : Function.Injective encN)
    (salt : ∀ i ∈ support (embed <$> ($ᵗ Ns : ProbComp Ns)), SaltBound p i) :
    Pr{let z ← (X).onlineCapped J ad 40 cut}[
      ¬ (accepted p e (observeGame p embed ((S).forget z.1.1)) ∧ (S).Recovered e encN z.1)] ≤
      maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ + ((44 * fourEll .sharedBit 4 cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card A +
        ((X).onlineLimitedScans J ad 40 (cut+1) + 45 / ((cut+1 : ℕ) : ℝ≥0∞))) ∧
    (∀ z ∈ support ((X).onlineCapped J ad 40 cut), z.2 ≤ cut+1) := by
  obtain ⟨eq,b,c⟩ := liveCapped p d e base dummy direct embed cut inj
  refine ⟨?_,c⟩
  exact issued_union p d e base (embed <$> ($ᵗ Ns)) direct
    ((X).onlineCapped J ad 40 cut)
    (fun z => observeGame p embed ((S).forget z.1.1))
    (fun z => (S).Recovered e encN z.1) _ salt eq b

end DeviceBinding.PSFour.Typed.Six
