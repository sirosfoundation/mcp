-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnLiveMixture
import DeviceBinding.PSFourOwnAvailability

/-! # Exact public rejection probability under the ordinary mask -/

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

private theorem draw_split {X : Type} (stop next : ProbComp X) (reject : X → Prop)
    (all : Pr{let v ← stop}[reject v] = 1) :
    Pr{let v ← (do
      let z ← $ᵗ BLSScalar
      if z = 0 then stop else next)}[reject v] =
    (blsOrder : ℝ≥0∞)⁻¹ + (1 - (blsOrder : ℝ≥0∞)⁻¹) * Pr{let v ← next}[reject v] := by
  classical
  have zero : Pr{let z ← $ᵗ BLSScalar}[z = 0] = (blsOrder : ℝ≥0∞)⁻¹ := by
    simpa only [ZMod.card] using PMDirect.single_zero (F := BLSScalar)
  rw [← zero, ← prEvent_not_eq_one_sub, prEvent_bind_eq_tsum,
    prEvent_eq_tsum_ite ($ᵗ BLSScalar) (fun z => z = 0),
    prEvent_eq_tsum_ite ($ᵗ BLSScalar) (fun z => ¬ z = 0),
    ← ENNReal.tsum_mul_right, ← tsum_add]
  refine tsum_congr fun z => ?_
  by_cases hz : z = 0
  · simp only [hz,ite_true,not_true_eq_false,ite_false,all,mul_one,zero_mul,add_zero]
  · simp only [hz,ite_false,not_false_eq_true,ite_true,zero_add]

variable (nonce : ProbComp PluginNonce)
local notation "publicRun" => fun direct => expose p d <$> live p d e base nonce direct

/-- Only the early PM branch is additional. Device failures still occur
on the surviving branch and are still visible. -/
theorem rejection_exact :
    Pr{let v ← publicRun false}[¬ Verifies p e v] =
    (blsOrder : ℝ≥0∞)⁻¹ + (1 - (blsOrder : ℝ≥0∞)⁻¹) *
      Pr{let v ← publicRun true}[¬ Verifies p e v] := by
  simp only [prEvent_map]
  rw [(live_mixture p d e base nonce).prEvent_eq]
  apply draw_split
  apply prEvent_eq_one_of_forall_mem_support
  intro u hu
  simp only [beforeDevice,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hu
  obtain ⟨x,_,i,_,rfl⟩ := hu
  simp [expose,Verifies]

end DeviceBinding.PSFour.Typed.Six
