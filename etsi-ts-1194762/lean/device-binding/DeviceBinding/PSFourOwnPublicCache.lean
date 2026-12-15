-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPublicSnapshot

/-! # Exact public view transport including the visible cache and abort -/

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

variable (direct : Bool) (nonce : ProbComp PluginNonce)

/-- The same public view as expose. The richer cache experiment
additionally keeps the failed wallet's last cache. -/
def viewOfCache (z : Export p × Cache H A) : Visible p GT :=
  (PS.publicKey p.base z.1.1,z.1.2.2.1,z.1.2.2.2.map (fun v => (v.1,z.2)))

theorem cache_visible :
    viewOfCache p <$> withCache p d e base direct nonce =
      expose p d <$> live p d e base nonce direct := by
  unfold live staged withCache
  simp only [map_bind,bind_assoc,bind_map_left,Functor.map_map]
  refine bind_congr_of_forall_mem_support _ fun x hx => ?_
  refine bind_congr fun i => ?_
  obtain ⟨empty,_,record⟩ := issued_inputs p d e base x hx
  let g := fun z : Option (Final p GT) =>
    (PS.publicKey p.base x.1,i,z.map (fun v => (v.1,v.2.2)))
  have eq := congrArg (fun act => g <$> act)
    (phase_public p d i e x.2.1 direct record)
  rw [Functor.map_map,map_bind] at eq
  rw [empty]
  refine Eq.trans ?_ eq
  apply congrArg (fun f => f <$> _)
  funext z
  rcases z with ⟨_|⟨o,a⟩,c⟩ <;> rfl

theorem snapshot_visible (dummy : (registered p).Packet)
    {Ns : Type} (embed : Ns → PluginNonce) [SampleableType Ns] :
    viewOfCache p <$> withSnapshot p d e base dummy direct embed =ᵈ
      expose p d <$> live p d e base (embed <$> ($ᵗ Ns)) direct := by
  rw [← cache_visible]
  exact EvalDistEq.map (snapshot_law p d e base dummy direct embed) (viewOfCache p)

end DeviceBinding.PSFour.Typed.Six
