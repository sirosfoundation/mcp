-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnKeep
import DeviceBinding.PSFourOwnClient
import DeviceBinding.PSFourOwnOriginalEvent

/-! # Couple the joint accessed cache to the actual issued wallet on every outcome -/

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

open Decoration

def keepRun (z : PS.Secret BLSScalar 6 × List (Fin 6 → RawIssuerMessage) ×
    PluginNonce × Step p GT) : Export p × Cache H A :=
  ((z.1,z.2.1,z.2.2.1,(restore p z.2.2.1 z.2.2.2).1),z.2.2.2.1.2)

noncomputable def withSnapshot : ProbComp (Export p × Cache H A) := do
  let x ← issue p e base (rawMessages d)
  let i ← $ᵗ Ns
  (fun z => keepRun p (x.1,x.2.2.2,embed i,z)) <$>
    checkpoint ((S).keys e) ((adv).phase2 x.2.1 i) x.2.2.1

noncomputable def withCache (nonce : ProbComp PluginNonce) : ProbComp (Export p × Cache H A) := do
  let x ← issue p e base (rawMessages d)
  let n ← nonce
  (fun z => ((x.1,x.2.2.2,n,z.1),z.2)) <$>
    (simulateQ roImpl (phase p d n e x.2.1 direct)).run x.2.2.1

theorem snapshot_law :
    withSnapshot p d e base dummy direct embed =ᵈ
      withCache p d e base direct (embed <$> ($ᵗ Ns)) := by
  unfold withSnapshot withCache
  refine EvalDistEq.bind_congr_of_support (issue p e base (rawMessages d)) fun x hx => ?_
  rw [bind_map_left]
  refine EvalDistEq.bind_right ($ᵗ Ns) fun i => ?_
  let wallet := phase p d (embed i) e x.2.1 direct
  have law := restore_joint p (embed i) e dummy wallet x.2.2.1 (by
    intro z hz o a ho
    obtain ⟨ok,cached⟩ := phase_support p d (embed i) e base direct x hx z hz o a ho
    exact ⟨ok.2.2.1,cached⟩)
  have out := EvalDistEq.map law (fun z => ((x.1,x.2.2.2,embed i,z.1),z.2))
  rw [Functor.map_map] at out
  exact out

end DeviceBinding.PSFour.Typed.Six
