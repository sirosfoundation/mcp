-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnIssuedPoint

/-! # Equivalence of the signed-coordinate and enrolled-key tests for this live credential -/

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

private local instance : Module P256Scalar P256Point :=
  p256ScalarModule p256_order_annihilates

local notation "X" => Setup.pair (profile := Profile.sharedBit) S e
local notation "F" => Setup.frame (profile := Profile.sharedBit) S e

/-- The actual public key obtained from the enrollment appears in this test.
It has the same truth value as checking the recovered limb vector. -/
def IssuedCertificate {Ns : Type} (z : (S).Saved (profile := .sharedBit) Ns) : Prop :=
  let o := z.1.2.2.2.1
  z.1.2.1 = [rawMessages d] ∧
  ∃ w : (F).CompositeWitness,
    (X).witnessReading z.2 = some w ∧
    w.core.values = messages d ∧
    PS.verify e p.base (PS.publicKey p.base z.1.1) (messages d) w.core.witness ∧
    (scalar p).polynomial (messages d) = o.1.scalar.nym ∧
    OnDevice p (d.val • p256Generator) o.1 (w.aux 2)


omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem issuedCertificate_iff {Ns : Type} (z : (S).Saved (profile := .sharedBit) Ns) :
    ForIssued p d e z ↔ IssuedCertificate p d e z := by
  constructor
  · rintro ⟨single,w,read,values,signed,nym,pt⟩
    exact ⟨single,w,read,values,signed,nym,(on_issued_point p d _ _).mp pt⟩
  · rintro ⟨single,w,read,values,signed,nym,pt⟩
    exact ⟨single,w,read,values,signed,nym,(on_issued_point p d _ _).mpr pt⟩

end DeviceBinding.PSFour.Typed.Six
