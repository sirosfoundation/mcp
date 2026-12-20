-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnStop

/-! # Every returned packet verifies and every stopped device leaves no packet -/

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

variable (nonce : ProbComp PluginNonce) (direct : Bool)
local notation "trial" => completeRun p d e base after nonce direct
local notation "pre" => test p d e base after nonce direct

theorem supported_packet {u : Transcript p d GT} (hu : u ∈ support trial) :
    Successful p d e u ↔ u.2 ≠ none := by
  obtain ⟨hx,_,ho,hp⟩ := reached p d e base after nonce direct hu
  constructor
  · rintro ⟨v,_,_,_,_,_,_,_,_,out,_,_,present,_⟩
    rw [present]
    exact Option.some_ne_none _
  · intro yes
    refine (post_iff p d u.1.2.1 e base after u.1.1 hx direct ho u.2 hp).mpr ?_
    by_contra no
    rw [post_stop p d u.1.2.1 e u.1.1.2.1 direct ho no] at hp
    exact yes (by simpa only [support_pure,Set.mem_singleton_iff] using hp)

end DeviceBinding.PSFour.Typed.Six
