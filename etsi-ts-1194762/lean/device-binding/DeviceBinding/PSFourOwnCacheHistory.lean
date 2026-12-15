-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnHeldPrivacy
import DeviceBinding.PSFourOwnCachePrivacy

/-! # Adaptive reuse of a held credential retaining all attempted table cells -/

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
local notation "C₃" => scalar p
variable (k : PS.Secret BLSScalar 6) (v : BLSScalarˣ)
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
local notation "holder" => PSDate.Config.issuedHolder (PSDatePm.Config.toConfig (scalar p)) base (rawMessages d) k v

/-- Separate fresh logical caches at each step. The observer retains
all earlier observations, and can choose both nonce and policy. -/
noncomputable def cacheWallet :
    Kernel Choice Unit (WalletResult p GT) :=
  fun i _ => (fun x => (x,())) <$> ((simulateQ roImpl (phase p d i.1 e holder i.2)).run (fun _ => none))

noncomputable def cacheSampler (pk : PS.Public BlsG2 6) :
    Kernel Choice Unit (WalletResult p GT) :=
  fun i _ => (fun x => (x,())) <$> simulateCache p e base i.2 pk i.1

include gen in
theorem heldCacheFee (i : Choice) :
    tv (cacheWallet p d e base k v i ()) (cacheSampler p e base (PS.publicKey p.base k) i ()) ≤
      deviceLoss := by
  let : MeasurableSpace (WalletResult p GT) := ⊤
  refine (Independent.distance_map (fun x => (x,())) _ _).trans ?_
  refine (measureETVDist_congr EvalDistEq.rfl
    (scalar_cache_step p d i.1 e base i.2 gen k v).symm).trans_le ?_
  exact phase_privacy p d i.1 e holder rfl i.2

include gen in
theorem heldCacheHistory {State : Type}
    (rs : List (Session.Step State Unit Choice (WalletResult p GT))) (init : State) :
    tv (Session.run (cacheWallet p d e base k v) rs init ())
       (Session.run (cacheSampler p e base (PS.publicKey p.base k)) rs init ()) ≤
         rs.length * deviceLoss := by
  refine (adaptive _ _ _ _ _).trans ?_
  induction rs generalizing init with
  | nil => exact zero_le
  | cons step tail ih =>
    rw [charge,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    refine average_le _ _ fun q _ => ?_
    exact add_le_add (heldCacheFee p d e base k v gen q.1)
      (average_le _ _ (fun out _ => ih _))

end DeviceBinding.PSFour.Typed.Six
