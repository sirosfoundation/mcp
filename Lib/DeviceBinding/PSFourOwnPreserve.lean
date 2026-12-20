-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnShift

/-! # Keep the DATE and PM private inputs under a change in the enrolled device -/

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

local notation "C₃" => scalar p
variable (d' : {s : P256Scalar // s ≠ 0})
    (w w' : PSDate.Holder 6 RawIssuerMessage) (t t' : (scalar p).Tape)
    (rec₁ : w.record = rawMessages d) (rec₂ : w'.record = rawMessages d')
    (changeOp : t'.two.opening = deltaBlind p d d' + t.two.opening)
include rec₁ rec₂ changeOp

theorem preserved_inputs :
    PS.commitments p.pg id (policy.encode ∘ w'.record) t'.two.opening =
      PS.commitments p.pg id (policy.encode ∘ w.record) t.two.opening ∧
    (C₃).toConfig.openingAtDate w' t'.two = (C₃).toConfig.openingAtDate w t.two ∧
    (C₃).pmOpening w' t' = (C₃).pmOpening w t ∧
    (C₃).nym w' = (C₃).nym w := by
  have kept := shift_ports p d t.two.opening d'
  have vec : policy.encode ∘ w.record = messages d := rec₁.symm ▸ raw_encode d
  have vec' : policy.encode ∘ w'.record = messages d' := rec₂.symm ▸ raw_encode d'
  refine ⟨?_,?_,?_,?_⟩
  · rw [vec',vec,changeOp]
    exact shift_commitments p d t.two.opening d'
  · change ((policy.encode ∘ w'.record) 0,t'.two.opening (C₃).date.position) =
      ((policy.encode ∘ w.record) 0,t.two.opening (C₃).date.position)
    rw [vec',vec,changeOp,kept.1]
    rfl
  · funext i
    change ((policy.encode ∘ w'.record) ((C₃).pm.positions i),t'.two.opening ((C₃).pm.positions i)) =
      ((policy.encode ∘ w.record) ((C₃).pm.positions i),t.two.opening ((C₃).pm.positions i))
    rw [vec',vec,changeOp,kept.2 i]
    refine Prod.ext ?_ rfl
    change messages d' (p.pm.positions i) = messages d (p.pm.positions i)
    rw [Subsingleton.elim i 0,p.position,messages_seed,messages_seed]
  · change (C₃).polynomial (policy.encode ∘ w'.record) = (C₃).polynomial (policy.encode ∘ w.record)
    rw [rec₁,rec₂,nym,nym]

end DeviceBinding.PSFour.Typed.Six
