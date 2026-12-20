-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPreparedPrivacy
import DeviceBinding.PSFourOwnCompleteView
import DeviceBinding.PSFourOwnUncut

/-! # Apply the device comparison before any success or mask selection -/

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

open Socket.Credential.Session MeasureTheory
local notation "C₃" => scalar p
variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (scalar p).Tape)
    (rec₁ : w.record = rawMessages d)
local notation "points" => PS.commitments p.pg id (messages d) t.two.opening

local notation "tag" => PSDatePm.Config.onTape (scalar p) w (hashVector p) t

include rec₁ in
theorem tape_privacy :
    tv (fullBranch p d n e w t)
      ((C₃).fresh e w n tag p.cyclic t >>= expand p n) ≤ deviceLoss := by
  let : MeasurableSpace (Option (Final p GT)) := ⊤
  refine (measureETVDist_congr EvalDistEq.rfl
    ((fresh_at p n e w t).bind_left (expand p n))).trans_le ?_
  by_cases k : (C₃).keep t.mask = true
  · simp only [k,ite_true,bind_map_left,fullBranch,gated,tryDevice]
    exact prepared_privacy p d n e w t rec₁
  · simp only [k,Bool.false_eq_true,ite_false,pure_bind,fullBranch,gated,post,expand]
    rw [measureETVDist_self]
    exact zero_le

variable (direct : Bool)
include rec₁ in
theorem unfiltered_privacy :
    tv (tapes p direct >>= fullBranch p d n e w)
      (uncut p n e w direct >>= expand p n) ≤ deviceLoss := by
  unfold uncut
  rw [bind_assoc]
  refine (weighted (tapes p direct) (tapes p direct) _ _ (fun _ => deviceLoss) ?_).trans ?_
  · exact fun u _ => tape_privacy p d n e w u rec₁
  · rw [same,zero_add]
    exact average_le _ _ fun _ _ => le_rfl

end DeviceBinding.PSFour.Typed.Six
