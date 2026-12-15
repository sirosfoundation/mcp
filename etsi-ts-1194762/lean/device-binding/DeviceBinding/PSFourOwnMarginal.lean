-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnProgram

/-! # The final read preserves the whole unfiltered issuer, nonce and device law -/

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

theorem original_law : Prod.fst <$> trial =ᵈ pre := by
  unfold completeRun
  rw [map_bind]
  refine (EvalDistEq.bind_right _ fun x => ?_).trans (show (pre >>= pure) =ᵈ pre by rw [bind_pure])
  simp only [Functor.map_map]
  rw [← bind_pure_comp]
  exact EvalDistEq.bind_const _ _

theorem reached {u : Transcript p d GT} (h : u ∈ support trial) :
    u.1.1 ∈ support runPrefix ∧ u.1.2.1 ∈ support nonce ∧
    u.1.2.2 ∈ support (run p d u.1.2.1 direct) ∧
    u.2 ∈ support (post p d u.1.2.1 e u.1.1.2.1 u.1.2.2) := by
  unfold completeRun test at h
  simp only [mem_support_bind_iff,support_map,Set.mem_image] at h
  obtain ⟨_,⟨x,hx,n,hn,o,ho,rfl⟩,packet,hp,rfl⟩ := h
  exact ⟨hx,hn,ho,hp⟩

end DeviceBinding.PSFour.Typed.Six
