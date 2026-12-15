-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPublicNonce

/-! # Compare the two real wallets at the same uniformly sampled nonce -/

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

open AnonymousEnrollment G9 G2 G1
variable (b : Parameters) (ex : (Fin 6 → BLSScalar) → BLSScalar) (direct : Bool)
    [DecidableEq GT]
local notation "coins" => (issuedNonce <$> ($ᵗ Fin (2^256) : ProbComp _))
local notation "ps" => fromBbs b
local notation "view" => expose ps d <$> live ps d e base coins direct
local notation "bs" => registeredCheck d e b ex
local notation "avg" => (($ᵗ Fin (2^256) : ProbComp _) >>= fun j => bs (registeredNonce j))

/-- A comparison of the two typed experiments at one nonce.
Each wallet has its own table. The BBS credential is fixed before
sampling the PS run. Neither side conditions on successful release. -/
noncomputable def compareWallets : ProbComp (Visible ps GT × Bool) := do
  let v ← view
  (fun t => (v,t)) <$> bs (asRegistered v.2.1)

theorem compare_ps :
    Prod.fst <$> compareWallets d e base b ex direct =ᵈ view := by
  unfold compareWallets
  rw [map_bind]
  have h : (view >>= fun v => pure v) =ᵈ view := by simp
  refine EvalDistEq.trans ?_ h
  refine EvalDistEq.bind_right view fun v => ?_
  rw [Functor.map_map,map_eq_bind_pure_comp]
  exact EvalDistEq.bind_const (bs (asRegistered v.2.1)) (pure v)

theorem compare_bbs :
    Prod.snd <$> compareWallets d e base b ex direct =ᵈ avg := by
  let g := fun i => bs (asRegistered i)
  have changeN := EvalDistEq.bind_left (visible_nonce ps d e base coins direct) g
  rw [bind_map_left] at changeN
  conv_rhs at changeN => rw [bind_map_left]
  simp only [asRegistered_issued] at changeN
  refine EvalDistEq.trans ?_ changeN
  unfold compareWallets
  rw [map_bind]
  refine EvalDistEq.bind_right view fun v => ?_
  rw [Functor.map_map]
  exact (by simp : id <$> bs (asRegistered v.2.1) =ᵈ bs (asRegistered v.2.1))

end DeviceBinding.PSFour.Typed.Six
