-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnInvoked
import DeviceBinding.PSFourOwnProjection

/-! # Exact identity of real verification before and after the optional packet projection -/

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

def accepted (z : Export p) : Prop :=
  match z.2.2.2 with
  | none => False
  | some (o,a) => (S).AcceptsPacket (profile := .sharedBit) e Subtype.val
      (z.1,z.2.1,z.2.2.1,o,a)

def observeGame {Ns : Type} (embed : Ns → PluginNonce)
    (z : (S).Original (profile := .sharedBit) Ns) : Export p :=
  (z.1,z.2.1,embed z.2.2.1,unmark p (embed z.2.2.1) z.2.2.2)

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem accepted_iff {Ns : Type} (embed : Ns → PluginNonce)
    (z : (S).Original (profile := .sharedBit) Ns) :
    accepted p e (observeGame p embed z) ↔
      (S).AcceptsPacket (profile := .sharedBit) e (fun i => (embed i).val) z := by
  obtain ⟨sk,log,i,o,a⟩ := z
  by_cases h : o.scalar.nonce.val = (embed i).val
  · simp only [observeGame,proper_packet p (embed i) o a h,accepted]
    rfl
  · simp only [observeGame,unmark,publishable,decide_eq_true_eq,h,ite_false,accepted,false_iff]
    exact fun ok => h ok.2.2.1

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem successful_accepted (u : Transcript p d GT) (h : Successful p d e u) :
    accepted p e (savedPacket p d u) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,out,_,_,send,_,_,_,_,_,pass,_⟩ := h
  simp only [savedPacket,send,Option.map_some,accepted]
  exact pass

end DeviceBinding.PSFour.Typed.Six
