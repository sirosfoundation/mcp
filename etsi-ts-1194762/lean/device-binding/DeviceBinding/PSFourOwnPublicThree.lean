-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnUncut
import DeviceBinding.PSDatePmDirectBound

/-! # Simulate all three scalar proofs without issuer or holder secrets -/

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
variable (direct : Bool)
noncomputable def publicThree (pk : PS.Public BlsG2 6) :
    ProbComp (Option (ScalarView GT)) :=
  let q : PSDatePm.Config.Request 6 0 RawIssuerMessage :=
    ⟨pk,Fin.elim0,n,p.pm.scopePoint⟩
  if direct then
    (C₃).directBoundSim e (hashVector p) p.cyclic base.val le_rfl q
  else (C₃).boundSim e (hashVector p) p.cyclic base.val q

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem public_three_eq
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (k : PS.Secret BLSScalar 6) (v : BLSScalarˣ) :
    let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
    uncut p n e w direct =ᵈ publicThree p n e base direct (PS.publicKey p.base k) := by
  let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
  obtain ⟨ok,pk⟩ := scalarEligible p d n e base k v
  change (C₃).publish w n =
    ⟨PS.publicKey p.base k,Fin.elim0,n,p.pm.scopePoint⟩ at pk
  unfold publicThree
  dsimp only
  rw [← pk]
  cases direct with
  | false => exact (C₃).boundPrivacy e w n (hashVector p) p.cyclic base.val gen ok
  | true => exact (C₃).directBoundPrivacy e w n (hashVector p) p.cyclic base.val le_rfl gen ok

end DeviceBinding.PSFour.Typed.Six
