-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnUniformBbs
import DeviceBinding.PSFourOwnUniformLive

/-! # Recover the actual nonce distribution from all displayed PS outcomes -/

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

open AnonymousEnrollment G9 G2 G1
variable (nonce : ProbComp PluginNonce) (direct : Bool)
local notation "actual" => expose p d <$> live p d e base nonce direct

/-- Keeping the actual public nonce includes every honest failure. -/
theorem visible_nonce :
    (fun z => z.2.1) <$> actual =ᵈ nonce := by
  simp only [live,staged,expose,Functor.map_map,map_bind,bind_map_left,bind_assoc]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (issue p e base (rawMessages d)) nonce)
  refine EvalDistEq.bind_right _ fun x => ?_
  have h : (nonce >>= fun i => pure i) =ᵈ nonce := by simp
  refine EvalDistEq.trans ?_ h
  refine EvalDistEq.bind_right _ fun i => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (run p d i direct) (pure i))
  refine EvalDistEq.bind_right _ fun o => ?_
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_const _ _

def asRegistered (i : PluginNonce) : Nonce :=
  if h : (bytes i.val).size = 32 then ⟨bytes i.val,h⟩ else registeredNonce 0

theorem asRegistered_issued (j : Fin (2^256)) :
    asRegistered (issuedNonce j) = registeredNonce j := by
  apply Subtype.ext
  simp only [asRegistered,issued_bytes,recoveryNonce_size,dite_eq_left,registeredNonce]

end DeviceBinding.PSFour.Typed.Six
