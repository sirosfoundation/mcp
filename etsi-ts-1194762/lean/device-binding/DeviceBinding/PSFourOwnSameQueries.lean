-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnSamePorts

/-! # Both predicate lookup addresses agree under the opening change -/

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


include same day nymEq draw mask in
omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem same_queries :
    let a := (C₃).onTape w (hashVector p) t
    let a' := (C₃).onTape w' (hashVector p) t'
    ∀ j : Fin 2, (C₃).queries e w' n a' t' p.cyclic j.succ =
        (C₃).queries e w n a t p.cyclic j.succ := by
  dsimp only
  rw [same_digest p w w' t t' same]
  have one : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
  intro j
  have cases' : j = 0 ∨ j = 1 := by omega
  rcases cases' with rfl | rfl
  · simp only [one,PSDatePm.Config.queries,PSDate.Config.queries,Fin.cases_succ,
      Fin.cases_zero,same_day p n w w' t t' same,day,draw]

  · simp only [one,PSDatePm.Config.queries,Fin.cases_succ,PSDatePm.Config.pmFirst,
      same_pm p n w w' t t' same nymEq,mask]


end DeviceBinding.PSFour.Typed.Six
