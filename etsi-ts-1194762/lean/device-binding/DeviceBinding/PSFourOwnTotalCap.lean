-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnTotal

/-! # Operationally capped specialization on the same live PS client -/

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
theorem total_capped (cut : ℕ) (inj : Function.Injective encN) :
    ((fun z => (S).forget z.1.1) <$> (X).onlineCapped J ad 40 cut =ᵈ raw) ∧
    Pr{let z ← (X).onlineCapped J ad 40 cut}[
      (S).AcceptsPacket e encN ((S).forget z.1.1) ∧ ¬ (S).Recovered e encN z.1] ≤
      (44 * fourEll .sharedBit 4 cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card A +
        ((X).onlineLimitedScans J ad 40 (cut+1) + 45 / ((cut+1 : ℕ) : ℝ≥0∞)) ∧
    (∀ z ∈ support ((X).onlineCapped J ad 40 cut), z.2 ≤ cut+1) := by
  obtain ⟨sign,prior,calls,_⟩ := client_budgets p d e dummy direct embed
  have H₀ := (S).originalCapped (profile := .sharedBit) e base encN adv 0 36 1 sign inj
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp
      (prior pk))
    (fun st i => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (calls st i)) cut
  refine ⟨H₀.1,H₀.2.1.trans_eq ?_,H₀.2.2⟩
  rw [Nat.cast_zero,mul_zero,ENNReal.zero_div,zero_add]
  rw [show ((36 : ℕ) : ℝ≥0∞) + 8 = 44 by norm_num,
      show ((36 : ℕ) : ℝ≥0∞) + 9 = 45 by norm_num]
  rfl

end DeviceBinding.PSFour.Typed.Six
