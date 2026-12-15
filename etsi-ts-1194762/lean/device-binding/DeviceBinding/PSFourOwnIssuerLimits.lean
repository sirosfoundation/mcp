-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnClient

/-! # One issuer query per actual online reduction even when extraction is stopped -/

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

variable (dummy : (registered p).Packet) (direct : Bool)
    {Ns : Type} (embed : Ns → PluginNonce) [SampleableType Ns]
local notation "adv" => registeredClient p d e dummy direct embed
local notation "ad" => Decoration.client (Setup.keys S e) adv
local notation "X" => Setup.pair (profile := Profile.sharedBit) S e
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "raw" => Decoration.play X J (Setup.keys S e) adv
local notation "encN" => (fun i => Subtype.val (embed i))

theorem issuer_budget (pk : PS.Public BlsG2 6) (cap : ℕ) :
    IsQueryBoundP ((X).forger ad 40 pk) (fun u => u.isRight = true) 1 ∧
    IsQueryBoundP ((X).reporter ad 40 pk) (fun u => u.isRight = true) 1 ∧
    IsQueryBoundP ((X).limitedMap ad 40 cap (X).authOut pk) (fun u => u.isRight = true) 1 ∧
    IsQueryBoundP ((X).limitedMap ad 40 cap (X).failOut pk) (fun u => u.isRight = true) 1 := by
  have sign : ∀ pk, IsQueryBoundP ((ad).phase1 pk) (fun u => u.isRight = true) 1 :=
    (client_budgets p d e dummy direct embed).1
  obtain ⟨f,rp⟩ := (X).issuer_calls ad 40 1 sign pk
  exact ⟨f,rp,(X).limitedMap_calls ad 40 cap (X).authOut pk 1 (sign pk),
    (X).limitedMap_calls ad 40 cap (X).failOut pk 1 (sign pk)⟩

end DeviceBinding.PSFour.Typed.Six
