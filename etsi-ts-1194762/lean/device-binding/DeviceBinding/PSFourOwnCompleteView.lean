-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnObserved

/-! # Full public view of the actual live issuer and all four protocols -/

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

local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "C₃" => scalar p
variable (nonce : ProbComp PluginNonce) (direct : Bool)
noncomputable def fullBranch (w : PSDate.Holder 6 RawIssuerMessage)
    (t : (scalar p).Tape) : ProbComp (Option (Final p GT)) :=
  gated p d n t >>= post p d n e w

/-- All four proofs and the whole live mixed cache are released together.
Stops remain visible with key and nonce and no released cache. -/
noncomputable def completeView : ProbComp (Visible p GT) :=
  expose p d <$> live p d e base nonce direct

def showAll (key : PS.Public BlsG2 6) (i : PluginNonce) (o : Option (Final p GT)) :
    Visible p GT := (key,i,o.map (fun v => (v.1,v.2.2)))

theorem completeView_eq :
    completeView p d e base nonce direct =ᵈ (do
      let k ← (J).keyGen
      let v ← (J).draw k
      let i ← nonce
      let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
      let y ← tapes p direct >>= fullBranch p d i e w
      pure (showAll p (PS.publicKey p.base k) i y)) := by
  unfold completeView live staged
  rw [draw_law]
  simp only [map_bind,bind_assoc,pure_bind,bind_map_left]
  refine EvalDistEq.bind_right _ fun k => ?_
  refine EvalDistEq.bind_right _ fun v => ?_
  refine EvalDistEq.bind_right _ fun i => ?_
  let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
  simp only [run,fullBranch,bind_assoc]
  refine EvalDistEq.bind_right _ fun t => ?_
  refine EvalDistEq.bind_right _ fun o => ?_
  erw [submit_eq p d i e w rfl o]
  simp only [map_eq_bind_pure_comp,bind_assoc]
  refine EvalDistEq.bind_right _ fun out => ?_
  exact EvalDistEq.rfl

end DeviceBinding.PSFour.Typed.Six
