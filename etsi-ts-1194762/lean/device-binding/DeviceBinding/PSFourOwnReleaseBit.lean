-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnCharge

/-! # The release bit exactly describes the residual conditional distance -/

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

open Socket.Credential.Session MeasureTheory
variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (scalar p).Tape)
theorem visible_bit (x : ProbComp Bool) :
    Option.isSome <$> (x >>= sendFields p n w t) =ᵈ x := by
  rw [map_bind]
  refine EvalDistEq.trans ?_ (show x >>= pure =ᵈ x by rw [bind_pure])
  exact EvalDistEq.bind_right _ (sent_or_none p n w t)

/-- At fixed reindexed openings the two real predicate packets
carry exactly the same distinguishing advantage as their release bits. -/
theorem exact_at_tape (x y : ProbComp Bool) :
    tv (x >>= sendFields p n w t) (y >>= sendFields p n w t) = tv x y := by
  refine le_antisymm (postprocess _ _ _) ?_
  have h := Independent.distance_map Option.isSome (x >>= sendFields p n w t)
    (y >>= sendFields p n w t)
  let : MeasurableSpace Bool := ⊤
  exact (measureETVDist_congr (visible_bit p n w t x).symm
    (visible_bit p n w t y).symm).trans_le h

end DeviceBinding.PSFour.Typed.Six
