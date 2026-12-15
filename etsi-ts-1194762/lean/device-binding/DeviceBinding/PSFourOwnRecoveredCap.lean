-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnOriginalLaw
import DeviceBinding.PSFourOwnTotalCap

/-! # Operationally stopped extraction for the same unfiltered PS wallet -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000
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
theorem liveCapped (cut : ℕ) (inj : Function.Injective encN) :
    ((fun z => observeGame p embed ((S).forget z.1.1)) <$> (X).onlineCapped J ad 40 cut =ᵈ
      savedPacket p d <$> live p d e base (embed <$> ($ᵗ Ns)) direct) ∧
    Pr{let z ← (X).onlineCapped J ad 40 cut}[
      accepted p e (observeGame p embed ((S).forget z.1.1)) ∧ ¬ (S).Recovered e encN z.1] ≤
      (44 * fourEll .sharedBit 4 cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card A +
        ((X).onlineLimitedScans J ad 40 (cut+1) + 45 / ((cut+1 : ℕ) : ℝ≥0∞)) ∧
    (∀ z ∈ support ((X).onlineCapped J ad 40 cut), z.2 ≤ cut+1) := by
  obtain ⟨eq,b,c⟩ := total_capped p d e base dummy direct embed cut inj
  have law := (EvalDistEq.map eq (observeGame p embed)).trans (honest_law p d e base dummy direct embed)
  rw [Functor.map_map] at law
  refine ⟨law,?_,c⟩
  simp only [accepted_iff]
  exact b

end DeviceBinding.PSFour.Typed.Six
