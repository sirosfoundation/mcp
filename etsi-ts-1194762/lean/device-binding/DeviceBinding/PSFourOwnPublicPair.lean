-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPublicScore

/-! # Retain the public transcript together with its acceptance outcome -/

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
local notation "auditRun" => withSnapshot p d e base dummy direct embed

/-- Distribution of the *pair* of public output and acceptance,
for the actual program. It is not conditioned on packet release. -/
theorem scored_view :
    (fun z => (viewOfCache p z,accepted p e z.1)) <$> auditRun =ᵈ
      (fun v => (v,Verifies p e v)) <$>
        (expose p d <$> live p d e base (embed <$> ($ᵗ Ns)) direct) := by
  have law := EvalDistEq.map (snapshot_visible p d e base direct dummy embed)
    (fun v => (v,Verifies p e v))
  refine EvalDistEq.trans ?_ law
  rw [Functor.map_map]
  rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  refine EvalDistEq.bind_congr_of_support auditRun fun z hz => ?_
  simp only [Function.comp_apply,(submitted_cache p d e base dummy direct embed z hz).2.2.1]
  exact EvalDistEq.rfl

end DeviceBinding.PSFour.Typed.Six
