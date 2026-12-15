-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPredicates

/-! # Retain both native proof fields on the same two predicate replies -/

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
variable (w w' : PSDate.Holder 6 RawIssuerMessage) (t t' : (scalar p).Tape)
    (key : w'.key = w.key)
    (same : PS.commitments p.pg id (policy.encode ∘ w'.record) t'.two.opening =
        PS.commitments p.pg id (policy.encode ∘ w.record) t.two.opening)
    (day : (scalar p).toConfig.openingAtDate w' t'.two = (scalar p).toConfig.openingAtDate w t.two)
    (op : (scalar p).pmOpening w' t' = (scalar p).pmOpening w t)
    (nymEq : (scalar p).nym w' = (scalar p).nym w)
    (draw : t'.two.date = t.two.date) (mask : t'.mask = t.mask)

include same in
theorem same_digest :
    (scalar p).onTape w' (hashVector p) t' = (scalar p).onTape w (hashVector p) t :=
  congrArg (hashVector p) same

include same in
theorem same_day (h : BindingDigest) :
    (scalar p).toConfig.dateStatement w' n h t'.two = (scalar p).toConfig.dateStatement w n h t.two :=
  congrArg (fun c : Fin 6 → BlsG1 => DateRangePortStatement.mk (c (scalar p).date.position) h n) same

include same nymEq in
theorem same_pm (h : BindingDigest) :
    (scalar p).pmStatement w' n h t' = (scalar p).pmStatement w n h t := by
  let f := fun (c : Fin 6 → BlsG1) (z : BlsG1) =>
    PolynomialPseudonymPortStatement.mk (c ∘ p.pm.positions) z h n
  exact congrArg₂ f same nymEq

include key same day op nymEq draw mask in
theorem same_predicates (ω ω' : Fin 3 → FieldWord)
    (d₁ : ω' 1 = ω 1) (d₂ : ω' 2 = ω 2) :
    let a := (scalar p).onTape w (hashVector p) t
    let a' := (scalar p).onTape w' (hashVector p) t'
    predicates ((scalar p).answer w' n a' t' p.cyclic ω').1 =
      predicates ((scalar p).answer w n a t p.cyclic ω).1 := by
  dsimp only
  rw [predicates_eq,predicates_eq,same_digest p w w' t t' same]
  unfold renderPredicates
  rw [same_day p n w w' t t' same,key,same,nymEq,op,day,mask,draw,d₁,d₂]

end DeviceBinding.PSFour.Typed.Six
