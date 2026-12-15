-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnLimitedTerms
import DeviceBinding.PSFourOwnMeasuredDate
import DeviceBinding.PSFourOwnTomCoefficients

/-! # Fixed generator games for the capped six-coordinate live client -/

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
local notation "client0" => registeredClient p d e dummy direct embed
local notation "ad" => Decoration.client (Setup.keys S e) client0
local notation "X" => Setup.pair (profile := Profile.sharedBit) S e
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "raw" => Decoration.play X J (Setup.keys S e) client0
local notation "encN" => (fun i => Subtype.val (embed i))


open Socket.Credential.Pair
variable (limit : ℕ)
local notation "trial" => Pair.onlineLimited X J ad 40 limit

noncomputable def limitedGames : ℝ≥0∞ :=
  onlineForge J ((X).limitedMap ad 40 limit (X).authOut) +
    adv (relExp [p.pg.Y0,p.pg.Y1] (relationRows <$>
      ((fun z => (X).scanPedersen z.1.2.2.2) <$> trial))) +
    (adv (relExp [p.pg.Y0,p.pg.Y1] (dateCoefficients <$>
      ((fun z => (X).pluginOut 0 z.1.2.2.2) <$> trial))) +
     adv (relExp [tomGT,tomHT] (tomCoefficients <$>
      ((fun z => (X).pluginOut 2 z.1.2.2.2) <$> trial))))

/-- Two distinct BLS reports use the same generator pair. The native
device report is scored separately on the Tom generators. -/
theorem limitedGames_eq : limitedTerms p d e base dummy direct limit = limitedGames p d e base dummy direct limit := by
  unfold limitedTerms limitedGames
  refine congrArg₂ (· + ·) (congrArg (_ + ·) ?_) (congrArg₂ (· + ·) ?_ ?_)
  · exact measured_consistency (X).frame.pg _
  · exact measured_date p e _
  · exact measured_device p e _

end DeviceBinding.PSFour.Typed.Six
