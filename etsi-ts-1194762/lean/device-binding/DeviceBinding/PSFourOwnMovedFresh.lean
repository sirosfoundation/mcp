-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnFreshFields
import DeviceBinding.PSFourOwnMoved
import DeviceBinding.PSFourOwnDistance

/-! # Same downstream presentation law under a coupled change of device -/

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

include rec₁ rec₂ key in
theorem moved_fresh :
    freshFields p n w' (replaceTape t) = freshFields p n w t := by
  obtain ⟨eq,da,pm,ny⟩ :=
    preserved_inputs p d d' w w' t (replaceTape t) rec₁ rec₂ rfl
  unfold freshFields
  apply bind_congr
  intro x
  apply bind_congr
  intro y
  apply congrArg pure
  have E := same_predicates p n w w' t (replaceTape t) key eq da pm ny rfl rfl
    (PSDatePm.Config.words x.1 x.1 y.1) (PSDatePm.Config.words x.1 x.1 y.1) rfl rfl
  exact E

open Socket.Credential.Session MeasureTheory

theorem mix_tv {I O : Type} (src : ProbComp I) (f g : I → ProbComp O)
    {fee : ℝ≥0∞} (h : ∀ i, tv (f i) (g i) ≤ fee) :
    tv (src >>= f) (src >>= g) ≤ fee := by
  refine (weighted src src f g (fun _ => fee) (fun u _ => h u)).trans ?_
  rw [same,zero_add]
  exact average_le _ _ fun _ _ => le_rfl

end DeviceBinding.PSFour.Typed.Six
