-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnClient

/-! # The PS failure and PM failure types have no inhabitants -/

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
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem no_core_failure
    (f : PS.Public BlsG2 6 → OracleComp
      (unifSpec + Issuance.Send BLSScalar BlsG1 BlsG1 6) (Option Empty)) :
    onlineFail J f = 0 := by
  apply prEvent_eq_zero_of_forall_mem_support
  rintro _ _ ⟨b,_⟩
  exact Empty.elim b

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem no_pm_failure
    (r : ProbComp (Option ((X).frame.Statement 1 × ((X).frame.meaning 1).Brk))) :
    (X).plugAdv 1 r = 0 := by
  apply prEvent_eq_zero_of_forall_mem_support
  rintro _ _ ⟨_,b,_⟩
  exact Empty.elim b

end DeviceBinding.PSFour.Typed.Six
