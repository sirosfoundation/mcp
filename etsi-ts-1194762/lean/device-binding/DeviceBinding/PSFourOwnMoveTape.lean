-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnScalar
import DeviceBinding.PSFourOwnMasks

/-! # Translate the initial opening tape under either actual pseudonym mask law -/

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

local notation "C₃" => scalar p
variable (a : Fin 6 → BLSScalar)

def movePair (t : (C₃).toConfig.Tape) : (C₃).toConfig.Tape :=
  { t with opening := a + t.opening }

def moveTape (t : (C₃).Tape) : (C₃).Tape :=
  { t with two := movePair p a t.two }

noncomputable local instance openingUnitTape : SampleableType BLSScalarˣ := SampleableType.ofFintype _

theorem move_pair_law :
    movePair p a <$> (C₃).toConfig.tapes =ᵈ (C₃).toConfig.tapes := by
  let rest : (Fin 6 → BLSScalar) → ProbComp (C₃).toConfig.Tape := fun op => do
    let r ← $ᵗ BLSScalarˣ
    let t ← $ᵗ BLSScalar
    let y ← $ᵗ (PS.Secrets BLSScalar 6 6)
    let z ← $ᵗ PSDate.Privacy.Board (C₃).date
    pure ⟨op,r,t,y,z⟩
  have eq := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (Equiv.addLeft a).bijective).bind_left rest
  rw [bind_map_left] at eq
  simp only [PSDate.Config.tapes,map_bind,map_pure]
  exact eq

theorem move_tape_law (direct : Bool) :
    moveTape p a <$> tapes p direct =ᵈ tapes p direct := by
  have eq := move_pair_law p a
  cases direct
  · have h := eq.bind_left (fun pair => do
      let m ← $ᵗ (Pseudonym.Openings BLSScalar 1)
      pure (⟨pair,m⟩ : (C₃).Tape))
    rw [bind_map_left] at h
    simp only [tapes,Bool.false_eq_true,ite_false,PSDatePm.Config.tapes,map_bind,map_pure]
    exact h
  · have h := eq.bind_left (fun pair => do
      let m ← $ᵗ (PMDirect.Coins BLSScalar 1)
      pure ((C₃).drawTape le_rfl pair m))
    rw [bind_map_left] at h
    simp only [tapes,ite_true,PSDatePm.Config.directTapes,map_bind,map_pure]
    exact h

end DeviceBinding.PSFour.Typed.Six
