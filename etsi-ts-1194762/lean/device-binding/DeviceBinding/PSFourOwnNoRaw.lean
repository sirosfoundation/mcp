-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnClient

/-! # A zero-disclosure credential produces no raw collision candidates -/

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

open Socket.Credential.Pair
local notation "X" => Setup.pair (profile := Profile.sharedBit) S e

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem no_raw_pair (o : (S).Output (profile := .sharedBit))
    (log : List (Fin 6 → RawIssuerMessage)) : (X).rawPairs o log = [] := by
  have nil : (X).frame.disclosed o = [] := by
    change List.ofFn (fun j : Fin 0 => ((scalar p).rev j,o.1.scalar.disclosed j)) = []
    exact List.ofFn_zero
  apply List.eq_nil_of_length_eq_zero
  rw [Pair.rawPairs_length,nil,List.length_nil,mul_zero]

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem no_raw_report (log : List (Fin 6 → RawIssuerMessage))
    (x : ExtOut ((S).Output (profile := .sharedBit)) ((S).Proofs (profile := .sharedBit))) :
    (X).scanEncoding log x = (default,default) := by
  rcases x with _|⟨o,w⟩
  · rfl
  · rw [Pair.scanEncoding,no_raw_pair]
    rfl

end DeviceBinding.PSFour.Typed.Six
