-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnSessions

/-! # One adaptive allowance for two scalar-only PS histories on different signed devices -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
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

local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "C₃" => scalar p
local notation "Oracle₃" => PSDatePm.Address GT 6 6 0
local notation "Cache₃" => PSDatePm.Config.Table GT 6 6 0
local notation "View₃" => PSDatePm.Config.View GT 6 6 0 1 RawIssuerMessage
open PSDatePm.BoundSession

open Socket.Credential.Session
variable [DecidableEq (PSDatePm.Address GT 6 6 0)] {State : Type}
local notation "Rounds" => List (Round State (PSDatePm.Address GT 6 6 0) FieldWord PluginNonce (Option (PSDatePm.Config.View GT 6 6 0 1 RawIssuerMessage)))

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
include base in
theorem scalarAdaptiveTwo (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (d' : {s : P256Scalar // s ≠ 0}) (sk : PS.Secret BLSScalar 6) (v v' : BLSScalarˣ)
    (rs : Rounds) (s : State) (t : Cache₃) (m q : ℕ) (ht : CacheSize t m)
    (cap : ∀ a ∈ rs, a.queries ≤ q) :
    let w := (C₃).toConfig.issuedHolder base (rawMessages d) sk v
    let u := (C₃).toConfig.issuedHolder base (rawMessages d') sk v'
    tv (Session.run (scalarReal p e w) (rs.map Round.step) s t)
      (Session.run (scalarReal p e u) (rs.map Round.step) s t) ≤
        allowance rs.length m q := by
  let w := (C₃).toConfig.issuedHolder base (rawMessages d) sk v
  let u := (C₃).toConfig.issuedHolder base (rawMessages d') sk v'
  let key := PS.publicKey p.base sk
  refine (oracle_bound (scalarReal p e w) (scalarReal p e u) (fun _ => True)
    (fun j => (j : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹) 3 ?_ ?_ rs s t m ht
      (allNonces _ _ _ _)).trans ?_
  · intro i _ z a ha
    exact (single_two e base.val w u gen (scalarRequest p i key) z
      (scalarEligible p d i e base sk v) (scalarEligible p d' i e base sk v')).trans
      (price_size _ _ a ha)
  · intro i _
    exact real_growth e u (scalarRequest p i key) (scalarEligible p d' i e base sk v')
  · simpa only [allowance,div_eq_mul_inv,zero_add,mul_zero] using
      affine_schedule 0 (blsOrder : ℝ≥0∞)⁻¹ 3 rs m q cap

end DeviceBinding.PSFour.Typed.Six
