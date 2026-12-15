-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnProgram

/-! # Completing a released device response adds exactly zero failure on supported inputs -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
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

theorem post_iff (x : Prefix GT) (hx : x ∈ support runPrefix)
    (direct : Bool) {o : Option (Draw p d n)}
    (ho : o ∈ support (run p d n direct))
    (packet : Option (Final p GT)) (h : packet ∈ support (post p d n e x.2.1 o)) :
    Good p d n e x o packet ↔ Released p d n o := by
  refine ⟨?_,fun hr => post_ok p d n e base after x hx direct ho hr packet h⟩
  rintro ⟨⟨t,z⟩,rfl,keep,U,salt,K,tr,body,xs,u,hz,hx',_⟩
  have drawn := supported_draw p d n direct ho
  refine ⟨⟨t,z⟩,rfl,keep,(sent_iff p d n t.two.opening (fun _ => none) drawn).mpr ?_⟩
  rw [hz]
  change tr.selected ≠ none
  rw [hx']
  exact Option.some_ne_none _

end DeviceBinding.PSFour.Typed.Six
