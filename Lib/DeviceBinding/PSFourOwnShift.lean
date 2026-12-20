-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnScalar

/-! # Preserve the two native scalar openings while changing only the enrolled key -/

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

variable (d' : {s : P256Scalar // s ≠ 0})
local notation "C₃" => scalar p
local notation "tape₃" => PSDatePm.Config.Tape (scalar p)

/-- Mathematical change of variables only. Computing an inverse of
the blinding map is not an operation of the presentation program. -/
noncomputable def deltaBlind : Fin 6 → BLSScalar := fun j =>
  (Equiv.ofBijective _ p.cyclic).symm ((messages d j - messages d' j) • p.pg.Y0)

theorem shift_commitments :
    PS.commitments p.pg id (messages d') (deltaBlind p d d' + r) =
    PS.commitments p.pg id (messages d) r := by
  funext j
  have eq : deltaBlind p d d' j • p.pg.Y1 = (messages d j - messages d' j) • p.pg.Y0 :=
    (Equiv.ofBijective _ p.cyclic).apply_symm_apply _
  simp only [PS.commitments,id_eq,Pi.add_apply,add_smul,eq,sub_smul]
  abel

theorem shift_kept (j : Fin 6) (h : messages d j = messages d' j) :
    (deltaBlind p d d' + r) j = r j := by
  have eq := congrFun (shift_commitments p d r d') j
  simp only [PS.commitments,id_eq,h] at eq
  exact p.cyclic.injective (add_left_cancel eq)

theorem shift_ports :
    (deltaBlind p d d' + r) (C₃).date.position = r (C₃).date.position ∧
    ∀ j, (deltaBlind p d d' + r) ((C₃).pm.positions j) = r ((C₃).pm.positions j) := by
  refine ⟨shift_kept p d r d' _ rfl,?_⟩
  intro j
  apply shift_kept
  change messages d (p.pm.positions j) = messages d' (p.pm.positions j)
  rw [Subsingleton.elim j 0,p.position,messages_seed,messages_seed]

end DeviceBinding.PSFour.Typed.Six
