-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnMoved
import DeviceBinding.PSFourOwnSameQueries

/-! # Unchanged DATE and PM proof law for any fixed typed scalar oracle -/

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

local notation "query" => fun (holder : PSDate.Holder 6 RawIssuerMessage) (u : PSDatePm.Config.Tape (scalar p)) =>
  PSDatePm.Config.queries (scalar p) e holder n
    (PSDatePm.Config.onTape (scalar p) holder (hashVector p) u) u (Provision.cyclic p)

variable (read : PSDatePm.Address GT 6 6 0 → FieldWord)
def onTable := projected p n w t (read ∘ query w t)

include rec₁ rec₂ key in
omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem onTable_law (direct : Bool) :
    (fun u => onTable p n e w' u read) <$> tapes p direct =ᵈ
      (fun u => onTable p n e w u read) <$> tapes p direct := by
  have law := (move_tape_law p (deltaBlind p d d') direct).map (fun u => onTable p n e w' u read)
  rw [Functor.map_map] at law
  have same : (fun u => onTable p n e w' (replaceTape u) read) =
      (fun u => onTable p n e w u read) := by
    funext u
    obtain ⟨eq,da,_,ny⟩ :=
      preserved_inputs p d d' w w' u (replaceTape u) rec₁ rec₂ rfl
    have qa := same_queries p n e w w' u (replaceTape u) eq da ny rfl rfl
    exact moved_projection p d n d' w w' rec₁ rec₂ key u _ _
      (congrArg read (qa 0)) (congrArg read (qa 1))
  rw [same] at law
  exact law.symm

end DeviceBinding.PSFour.Typed.Six
