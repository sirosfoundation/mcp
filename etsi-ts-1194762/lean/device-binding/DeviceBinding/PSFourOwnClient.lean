-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPhase
import DeviceBinding.PSFourOwnProjection
import DeviceBinding.PSFourEndpoint

/-! # The total registered PS issuer game with one fresh live signer and four charged verifier reads -/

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

variable (dummy : (registered p).Packet) (direct : Bool)
    {Ns : Type} (nonceAt : Ns → PluginNonce)
local notation "packed" => fun st i =>
  totalWallet p (nonceAt i) dummy (phase p d (nonceAt i) e st direct)

/-- Credential request on the original raw vector. Padding is local to
the verifier interface, after all real attempts. -/
noncomputable def registeredClient :
    UnfAdv H A BlsG1 BlsG1 RawIssuerMessage Ns (S).Packet (PS.Public BlsG2 6) 6 :=
  HolderPorts.client S (rawMessages d) (packed)

local notation "P" => registeredClient p d e dummy direct nonceAt

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem client_budgets :
    (∀ pk, IsQueryBoundP ((P).phase1 pk) (fun u => u.isRight = true) 1) ∧
    (∀ pk, IsQueryBoundP ((P).phase1 pk) (· matches .inl (.inr _)) 0) ∧
    (∀ w i, IsQueryBoundP ((P).phase2 w i) (· matches .inr _) 36) ∧
    ∀ w i, IsQueryBoundP ((Decoration.client ((S).keys e) (P)).phase2 w i)
        (· matches .inr _) 40 := by
  obtain ⟨sign,hash⟩ := HolderPorts.calls S (rawMessages d) (packed)
  have limit (w : (P).St) (i : Ns) : IsQueryBoundP ((P).phase2 w i) (· matches .inr _) 36 := by
    refine total_calls p _ dummy _ ?_
    exact (isQueryBoundP_congr_pred fun j => by cases j <;> rfl).mp
      (phase_calls p d (nonceAt i) e w direct)
  refine ⟨sign,fun k => ?_,limit,fun w i => ?_⟩
  · exact (isQueryBoundP_congr_pred fun j => by rcases j with (_ | _) | _ <;> rfl).mp (hash k)
  · exact (isQueryBoundP_congr_pred fun j => by cases j <;> rfl).mp
      (Decoration.calls ((S).keys e) (P) 36 (fun u v =>
        (isQueryBoundP_congr_pred fun j => by cases j <;> rfl).mp (limit u v)) w i)

end DeviceBinding.PSFour.Typed.Six
