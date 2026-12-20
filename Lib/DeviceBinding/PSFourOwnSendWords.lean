-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnFinishTriple
import DeviceBinding.PSFourOwnFieldBranch

/-! # Keep the full scalar packet on a real device release -/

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
variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (scalar p).Tape)
    (rec₁ : w.record = rawMessages d)
local notation "afterTriple" => Option.map (finalScalar p e)
open scoped Classical
noncomputable def sendWords (b : Bool) : ProbComp (Option (ScalarView GT)) :=
  if b then some <$> threeWords p n e w t else pure none

variable (valid : (scalar p).Valid e w)
include rec₁ valid in
theorem device_triple (z : Attempt p d n t.two.opening)
    (hz : z ∈ support (device p d n t.two.opening)) :
    afterTriple <$> post p d n e w (some ⟨t,z⟩) =ᵈ
      sendWords p n e w t (decide (¬ aborts z.view)) := by
  change afterTriple <$> finishView p n e _ w t z =ᵈ _
  unfold finishView sendWords
  by_cases ha : aborts z.view
  · rw [read_aborted p d n t.two.opening z ha]
    simp only [ha,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,map_pure,Option.map_none]
    exact EvalDistEq.rfl
  · obtain ⟨U,salt,K,tr,body,xs,h,hx⟩ := view_eq_of_not_aborts ha
    obtain ⟨v,hv,ok⟩ := supplied (cfg := cfg) request domain
      (PS.commitments p.pg id (messages d) t.two.opening) salt p.pg 128 32 p.digest n
      fits (deviceWitness (cfg := cfg) request domain p.pg 128 32 p.digest n (messages d)
        t.two.opening d) (admitsDevice p d n t.two.opening) (fun _ => none)
      (Or.inr (Or.inr rfl)) validTransfer rfl hz h hx
    simp only [hv,decide_eq_true ha,ite_true]
    have law := (finish_triple p d n e w t _ v
      (clean_device p d n t.two.opening z hz) _ _ valid rec₁ ok).map some
    rw [Functor.map_map] at law ⊢
    exact law


noncomputable def releaseBranch : ProbComp (Option (ScalarView GT)) :=
  gated p d n t >>= fun o => afterTriple <$> post p d n e w o


include rec₁ valid in
theorem triple_branch :
    releaseBranch p d n e w t =ᵈ
      (if (C₃).keep t.mask then deviceBit p d n t >>= sendWords p n e w t
       else (pure none : ProbComp (Option (ScalarView GT)))) := by
  unfold releaseBranch gated
  by_cases k : (C₃).keep t.mask = true
  · simp only [k,ite_true,tryDevice,deviceBit,bind_map_left]
    exact EvalDistEq.bind_congr_of_support _ fun z hz => device_triple p d n e w t rec₁ valid z hz
  · simp only [k,post]
    exact EvalDistEq.rfl

end DeviceBinding.PSFour.Typed.Six
