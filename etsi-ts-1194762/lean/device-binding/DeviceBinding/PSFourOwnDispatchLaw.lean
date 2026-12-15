-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnDispatchPublic
import DeviceBinding.PSFourOwnDeviceFields

/-! # Factor the original unfiltered wallet before switching device laws -/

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

variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (scalar p).Tape)
    (rec₁ : w.record = rawMessages d)
local notation "points" => PS.commitments p.pg id (messages d) t.two.opening

/- Only use real device support here. The resulting continuation is
defined for every output of the public device simulator. -/
include rec₁ in
theorem dispatch_law (z : Attempt p d n t.two.opening)
    (hz : z ∈ support (device p d n t.two.opening)) :
    finishView p n e points w t z =ᵈ
      (threeWords p n e w t >>= dispatchPublic p n points z) := by
  unfold finishView
  by_cases ha : aborts z.view
  · rw [read_aborted p d n t.two.opening z ha]
    refine EvalDistEq.trans (EvalDistEq.bind_const (threeWords p n e w t) _).symm ?_
    refine EvalDistEq.bind_right _ fun s => ?_
    unfold dispatchPublic
    rw [read_aborted p d n t.two.opening z ha]
  · obtain ⟨U,salt,K,tr,body,xs,h,hx⟩ := view_eq_of_not_aborts ha
    obtain ⟨v,hv,ok⟩ := supplied (cfg := cfg) request domain
      (PS.commitments p.pg id (messages d) t.two.opening) salt p.pg 128 32 p.digest n
      fits (deviceWitness (cfg := cfg) request domain p.pg 128 32 p.digest n (messages d)
        t.two.opening d) (admitsDevice p d n t.two.opening) (fun _ => none)
      (Or.inr (Or.inr rfl)) validTransfer rfl hz h hx
    simp only [hv]
    rw [finish_restore p d n e w t _ v
      (clean_device p d n t.two.opening z hz) _ _ rec₁ ok]
    refine ((decorate_eq p n e (widen (cfg := cfg) (count (cfg := cfg) request domain points p.pg 128 32 p.digest n) z.cache) v w t).map some).trans ?_
    rw [map_bind]
    refine EvalDistEq.bind_right _ fun s => ?_
    unfold dispatchPublic
    rw [hv]

end DeviceBinding.PSFour.Typed.Six
