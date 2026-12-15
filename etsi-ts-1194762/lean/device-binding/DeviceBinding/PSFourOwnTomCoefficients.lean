-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnRelations

/-! # Express the two actual device openings in the Tom generator game -/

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

local notation "X" => Setup.pair (profile := Profile.sharedBit) S e

/-- This map depends only on the two returned Tom openings. -/
def tomCoefficients {Stmt : Type} (r : Option (Stmt × BindingCollision TomScalar)) :
    List TomScalar :=
  relationRows (r.map (fun x => (x.2.first,x.2.second)))

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem device_report (r : Option ((X).frame.Statement 2 × ((X).frame.meaning 2).Brk)) :
    IsGenRel [tomGT,tomHT] (tomCoefficients r) ↔
      ∃ s b, r = some (s,b) ∧ ((X).frame.meaning 2).breaks s b := by
  suffices h : ∀ z : Option ((X).frame.Statement 2 × BindingCollision TomScalar),
      IsGenRel [tomGT,tomHT] (tomCoefficients z) ↔
      ∃ s b, z = some (s,b) ∧ b.first ≠ b.second ∧
        b.first.1 • tomGT + b.first.2 • tomHT = b.second.1 • tomGT + b.second.2 • tomHT from h r
  intro z
  unfold tomCoefficients
  rw [relationRows_iff (⟨tomGT,tomHT⟩ : PedGens TomPoint)]
  rcases z with _|⟨s,b⟩
  · simp
  constructor
  · rintro ⟨u,v,eq,hne,rel⟩
    cases eq
    refine ⟨s,b,rfl,hne,?_⟩
    rw [sub_smul,sub_smul,sub_add_sub_comm,sub_eq_zero] at rel
    exact rel
  · rintro ⟨s',b',eq,hne,rel⟩
    cases eq
    refine ⟨b.first,b.second,rfl,hne,?_⟩
    rw [sub_smul,sub_smul,sub_add_sub_comm,sub_eq_zero]
    exact rel

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem measured_device (r : ProbComp (Option ((X).frame.Statement 2 × ((X).frame.meaning 2).Brk))) :
    (X).plugAdv 2 r = adv (relExp [tomGT,tomHT] (tomCoefficients <$> r)) := by
  refine Eq.trans ?_ (measured_relation [tomGT,tomHT] r tomCoefficients).symm
  apply prEvent_congr_of_support
  exact fun z _ => (device_report p e z).symm

end DeviceBinding.PSFour.Typed.Six
