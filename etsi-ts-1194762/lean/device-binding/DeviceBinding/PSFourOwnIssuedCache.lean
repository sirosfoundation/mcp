-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPhaseSupport
import DeviceBinding.PSFourOwnRestored

/-! # Retain the wallet cache across charged readback, even on failure -/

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

open Decoration
variable (dummy : (registered p).Packet) (direct : Bool)
    (x : Prefix GT) (hx : x ∈ support (issue p e base (rawMessages d)))
local notation "client" => phase p d n e (Prod.fst (Prod.snd x)) direct
local notation "total" => totalWallet p n dummy client

include hx

theorem issued_cache :
    decode p n <$> checkpoint ((S).keys e) total x.2.2.1 =ᵈ
      saved p <$> (simulateQ roImpl client).run x.2.2.1 := by
  apply restore_cache
  intro z hz o a ho
  exact (phase_support p d n e base direct x hx z hz o a ho).1.2.2.1

theorem issued_answers :
    unmark p n <$> Decoration.original ((S).keys e) x.2.2.1 total =ᵈ
      Prod.fst <$> (simulateQ roImpl client).run x.2.2.1 := by
  apply restore_checked
  intro z hz o a ho
  obtain ⟨ok,cached⟩ := phase_support p d n e base direct x hx z hz o a ho
  exact ⟨ok.2.2.1,cached⟩

end DeviceBinding.PSFour.Typed.Six
