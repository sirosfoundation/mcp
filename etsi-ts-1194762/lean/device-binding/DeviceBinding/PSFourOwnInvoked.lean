-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPhaseSupport

/-! # Preserve the unfiltered issued key, raw log, nonce, packet and responses -/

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

abbrev Export (p : Provision) :=
  PS.Secret BLSScalar 6 × List (Fin 6 → RawIssuerMessage) × PluginNonce × Option (ReadPacket p)

def savedPacket (u : Transcript p d GT) : Export p :=
  (u.1.1.1,u.1.1.2.2.2,u.1.2.1,u.2.map (fun v => (v.1,v.2.1)))

variable (direct : Bool)
noncomputable def invoked (nonce : ProbComp PluginNonce) : ProbComp (Export p) := do
  let x ← issue p e base (rawMessages d)
  let i ← nonce
  let z ← (simulateQ roImpl (phase p d i e x.2.1 direct)).run x.2.2.1
  pure (x.1,x.2.2.2,i,z.1)

theorem invoked_law (nonce : ProbComp PluginNonce) :
    savedPacket p d <$> live p d e base nonce direct =
      invoked p d e base direct nonce := by
  unfold live staged invoked
  simp only [map_bind,bind_assoc,bind_map_left,Functor.map_map]
  refine bind_congr_of_forall_mem_support _ fun x hx => ?_
  refine bind_congr fun i => ?_
  obtain ⟨empty,_,record⟩ := issued_inputs p d e base x hx
  let g := fun z : Option (Final p GT) =>
    (x.1,x.2.2.2,i,z.map (fun v => (v.1,v.2.1)))
  have eq := congrArg (fun act => g <$> act)
    (phase_public p d i e x.2.1 direct record).symm
  rw [map_bind,Functor.map_map] at eq
  rw [empty]
  refine eq.trans ?_
  rw [map_eq_bind_pure_comp]
  apply bind_congr
  rintro ⟨_|⟨o,a⟩,c⟩ <;> rfl

end DeviceBinding.PSFour.Typed.Six
