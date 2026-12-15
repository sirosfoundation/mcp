-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnEndpoint

/-! # Represent optional rejection in a total verifier experiment -/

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

/-- The extra slot is a marker for the total typed challenger. It cannot
pass the actual nonce test and is decoded back to the original abort. -/
def other (m : PluginNonce) : PluginNonce :=
  if m.val = [] then ⟨[0],by decide⟩ else ⟨[],by decide⟩

theorem other_ne : (other n).val ≠ n.val := by
  unfold other
  split
  · next h => simp [h]
  · next h => exact Ne.symm h

def sentinel (dummy : (S).Packet) : (S).Packet :=
  {dummy with scalar := {dummy.scalar with nonce := other n}}

def publishable (x : (S).Packet) : Bool := decide (x.scalar.nonce.val = n.val)

def unmark {Y : Type} (z : (S).Packet × Y) : Option ((S).Packet × Y) :=
  if publishable p n z.1 then some z else none

theorem abort_marker (dummy : (S).Packet) (a : Fin 4 → A) :
    unmark p n (sentinel p n dummy,a) = none := by
  simp [unmark,publishable,sentinel,other_ne]

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem marker_rejected (dummy : (S).Packet) (a : Fin 4 → A)
    (k : PS.Secret BLSScalar 6) (log : List (Fin 6 → RawIssuerMessage)) :
    ¬ (S).AcceptsPacket (profile := .sharedBit) e Subtype.val
      (k,log,n,sentinel p n dummy,a) := by
  intro h
  exact other_ne n h.2.2.1

theorem proper_packet {Y : Type} (o : (S).Packet) (y : Y) (agrees : o.scalar.nonce.val = n.val) :
    unmark p n (o,y) = some (o,y) := by
  simp [unmark,publishable,agrees]

end DeviceBinding.PSFour.Typed.Six
