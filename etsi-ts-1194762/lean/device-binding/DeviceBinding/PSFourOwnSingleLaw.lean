-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnSingle

/-! # Lift the unique logged record through an arbitrary retained recovery marginal -/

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
local notation "actual" => savedPacket p d <$> live p d e base nonce direct

theorem saved_single (x : Export p) (hx : x ∈ support actual) :
    x.2.1 = [rawMessages d] := by
  rw [invoked_law] at hx
  simp only [invoked,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hx
  obtain ⟨k,hk,_,_,_,_,rfl⟩ := hx
  exact (issued_inputs p d e base k hk).2.1

theorem issued_strengthen {Y Ns : Type} (P : ProbComp Y)
    (read : Y → (S).Saved (profile := .sharedBit) Ns)
    (embed : Ns → PluginNonce)
    (law : (fun z => observeGame p embed ((S).forget (read z).1)) <$> P =ᵈ actual)
    (δ : ℝ≥0∞)
    (miss : Pr{let z ← P}[
      ¬ (accepted p e (observeGame p embed ((S).forget (read z).1)) ∧
        (S).Recovered e (fun i => (embed i).val) (read z))] ≤ δ) :
    Pr{let z ← P}[
      ¬ (accepted p e (observeGame p embed ((S).forget (read z).1)) ∧
        (S).Recovered e (fun i => (embed i).val) (read z) ∧ ForIssued p d e (read z))] ≤ δ := by
  refine Eq.trans_le ?_ miss
  apply prEvent_congr_of_support
  intro z hz
  have reached : observeGame p embed ((S).forget (read z).1) ∈ support actual := by
    rw [← support_eq_of_evalDistEq law,support_map]
    exact ⟨z,hz,rfl⟩
  have single : (read z).1.2.1 = [rawMessages d] := saved_single p d e base nonce direct _ reached
  apply not_congr
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h =>
    ⟨h.1,h.2,recovered_issued p d e (fun i => (embed i).val) (read z) single h.2⟩⟩

end DeviceBinding.PSFour.Typed.Six
