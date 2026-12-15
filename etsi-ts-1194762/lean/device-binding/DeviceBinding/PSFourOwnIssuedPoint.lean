-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnSingle

/-! # Identify the returned signature and K at the original six-message device key -/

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

/-- Only the issued public point is used to check the exact returned pair. -/
def OnDevice (Q : P256Point) (o : (S).Packet) (sig : Signing.Signature P256Scalar) : Prop :=
  let h := deviceSignatureRepresentative (p.digest o.message.val)
  Q ≠ 0 ∧ SignatureValid p256XModOrder p256Generator Q h sig.1 sig.2 ∧
    Signing.verificationPoint p256Generator Q h sig =
      (signingTarget (S).device o).presentedK

theorem on_issued_point (o : (S).Packet) (sig : Signing.Signature P256Scalar) :
    (S).AtPoint o (messages d) sig ↔ OnDevice p (d.val • p256Generator) o sig := by
  have issued := (messages_canonical d).2
  constructor
  · rintro ⟨Q,ne,coords,valid,atK⟩
    rw [List.map_ofFn] at coords
    have same := p256CanonicalCoordinates_injective (coords.trans issued.symm)
    subst Q
    exact ⟨ne,valid,atK⟩
  · rintro ⟨ne,valid,atK⟩
    refine ⟨d.val • p256Generator,ne,?_,valid,atK⟩
    rw [List.map_ofFn]
    exact issued

local notation "X" => Setup.pair (profile := Profile.sharedBit) S e
local notation "F" => Setup.frame (profile := Profile.sharedBit) S e

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem issued_device {Ns : Type} (z : (S).Saved (profile := .sharedBit) Ns)
    (h : ForIssued p d e z) :
    ∃ w : (F).CompositeWitness, (X).witnessReading z.2 = some w ∧
      w.core.values = messages d ∧
      OnDevice p (d.val • p256Generator) z.1.2.2.2.1.1 (w.aux 2) := by
  obtain ⟨_,w,read,values,_,_,pt⟩ := h
  exact ⟨w,read,values,(on_issued_point p d _ _).mp pt⟩

end DeviceBinding.PSFour.Typed.Six
