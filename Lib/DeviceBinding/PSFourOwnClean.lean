-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnFinish
import DeviceBinding.PSFourOwnScalar
import DeviceBinding.PSFourOwnDraw

/-! # The native device leaves the two actual predicate addresses untouched -/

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
variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (scalar p).Tape)
    (last : Cache Key (MixedChallenge .sharedBit 4 cfg.reps cfg.bc))
    (s : (registered p).codec.Stmt) (f : (registered p).codec.First)
local notation "ask" => Setup.walletQueries S e w n t (Provision.cyclic p) s f
local notation "tag" => PSDatePm.Config.onTape (scalar p) w (hashVector p) t

def Clean (last : Cache Key A) : Prop := ∀ u, last (.inl u) = none

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem predicate_addresses (cl : Clean last) :
    carry last (ask 1) = none ∧ carry last (ask 2) = none ∧
    ask 1 ≠ ask 0 ∧ ask 2 ≠ ask 0 ∧ ask 2 ≠ ask 1 := by
  let digest := p.digest (DeviceCanonicalCodecs.Stmt.decoded (S).codec s).env
  let q := (C₃).queries e w n digest t p.cyclic
  have identified (j : Fin 3) : PSDatePm.Family.tag (q j) = j := by
    fin_cases j <;> rfl
  have separate : Function.Injective (fun i => Setup.translate (q i)) := by
    intro i j h
    exact (identified _).symm.trans ((congrArg PSDatePm.Family.tag
      (Setup.translate_injective h)).trans (identified _))
  have clear (y : PSDatePm.Address GT 6 6 0) : carry last (Setup.translate y) = none := by
    rcases y with v|⟨j,u⟩
    · rfl
    change last (scalarKey j.succ u) = none
    unfold scalarKey
    split <;> apply cl
  exact ⟨clear (q 1),clear (q 2),separate.ne (by decide : (1 : Fin 3) ≠ 0),
    separate.ne (by decide : (2 : Fin 3) ≠ 0),separate.ne (by decide : (2 : Fin 3) ≠ 1)⟩

local notation "width" => count (cfg := cfg) request domain pts p.pg 128 32 p.digest n
theorem clean_device (v : Attempt p d n r) (hv : v ∈ support (device p d n r)) :
    Clean (widen (cfg := cfg) width v.cache) := by
  intro u
  unfold widen
  rw [realMixed_preserves_scalar registeredDevicePointEncoding C W (fun _ => none) hv u]
  rfl

end DeviceBinding.PSFour.Typed.Six
