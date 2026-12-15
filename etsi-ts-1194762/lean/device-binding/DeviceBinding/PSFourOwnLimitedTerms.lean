-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnEmptyCases
import DeviceBinding.PSFourOwnNoRaw
import DeviceBinding.PSFourOwnUniformCap

/-! # Keep precisely the surviving stopped-client advantages at each limit -/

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

variable (dummy : (registered p).Packet) (direct : Bool)
local notation "embed" => issuedNonce
local notation "adv" => registeredClient p d e dummy direct embed
local notation "ad" => Decoration.client (Setup.keys S e) adv
local notation "X" => Setup.pair (profile := Profile.sharedBit) S e
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "raw" => Decoration.play X J (Setup.keys S e) adv
local notation "encN" => (fun i => Subtype.val (embed i))


open Socket.Credential.Pair
variable (limit : ℕ)
local notation "trial" => Pair.onlineLimited X J ad 40 limit

noncomputable def limitedTerms : ℝ≥0∞ :=
  onlineForge J ((X).limitedMap ad 40 limit (X).authOut) +
    pedAdv (X).frame.pg ((fun z => (X).scanPedersen z.1.2.2.2) <$> trial) +
    ((X).plugAdv 0 ((fun z => (X).pluginOut 0 z.1.2.2.2) <$> trial) +
      (X).plugAdv 2 ((fun z => (X).pluginOut 2 z.1.2.2.2) <$> trial))

theorem limitedTerms_eq :
    (X).onlineLimitedScans J ad 40 limit =
      limitedTerms p d e base dummy direct limit := by
  have rawZero : encAdv (X).frame.enc
      ((fun z => (X).scanEncoding z.1.2.1 z.1.2.2.2) <$> trial) = 0 := by
    unfold encAdv
    rw [prEvent_map]
    apply prEvent_eq_zero_of_forall_mem_support
    intro z _ h
    rw [no_raw_report] at h
    exact h.1 rfl
  unfold onlineLimitedScans limitedTerms
  have erase (f : Fin 3 → ℝ≥0∞) (h : f 1 = 0) :
      ∑ i, f i = f 0 + f 2 := by rw [Fin.sum_univ_three,h,add_zero]
  have nomid := erase (fun j => (X).plugAdv j
    ((fun z => (X).pluginOut j z.1.2.2.2) <$> trial)) (no_pm_failure p e _)
  have nofail : onlineFail J ((X).limitedMap ad 40 limit (X).failOut) = 0 :=
    no_core_failure p e base _
  rw [rawZero,nomid,add_zero]
  erw [nofail]
  rw [add_zero]
  rfl

end DeviceBinding.PSFour.Typed.Six
