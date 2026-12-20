-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnMoveTape
import DeviceBinding.PSFourOwnPreserve
import DeviceBinding.PSFourOwnSamePorts

/-! # Changing the device costs zero for the two scalar predicates at common replies -/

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
variable (d' : {s : P256Scalar // s ≠ 0})
    (w w' : PSDate.Holder 6 RawIssuerMessage)
    (rec₁ : w.record = rawMessages d) (rec₂ : w'.record = rawMessages d')
    (key : w'.key = w.key)
local notation "replaceTape" => moveTape p (deltaBlind p d d')
variable (t : (scalar p).Tape)

/-- The selected proof fields are insensitive to the core challenge.
This is before the final device release decision. -/
def projected (ω : Fin 3 → FieldWord) : Option PredicateView :=
  if (C₃).keep t.mask then
    some (predicates ((C₃).answer w n ((C₃).onTape w (hashVector p) t) t p.cyclic ω).1)
  else none

include rec₁ rec₂ key in
theorem moved_projection (ω ω' : Fin 3 → FieldWord)
    (d₁ : ω' 1 = ω 1) (d₂ : ω' 2 = ω 2) :
    projected p n w' (replaceTape t) ω' = projected p n w t ω := by
  obtain ⟨eq,da,pm,ny⟩ :=
    preserved_inputs p d d' w w' t (replaceTape t) rec₁ rec₂ rfl
  unfold projected
  rw [same_predicates p n w w' t (replaceTape t) key eq da pm ny rfl rfl ω ω' d₁ d₂]
  rfl

include rec₁ rec₂ key in
theorem projected_law (direct : Bool) (ω ω' : Fin 3 → FieldWord)
    (d₁ : ω' 1 = ω 1) (d₂ : ω' 2 = ω 2) :
    (fun u => projected p n w' u ω') <$> tapes p direct =ᵈ
      (fun u => projected p n w u ω) <$> tapes p direct := by
  have law := (move_tape_law p (deltaBlind p d d') direct).map (fun u => projected p n w' u ω')
  rw [Functor.map_map] at law
  have eq : (fun u => projected p n w' (replaceTape u) ω') =
      (fun u => projected p n w u ω) := funext fun u =>
    moved_projection p d n d' w w' rec₁ rec₂ key u ω ω' d₁ d₂
  rw [eq] at law
  exact law.symm

end DeviceBinding.PSFour.Typed.Six
