-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnLiveMixture

/-! # Recover the ordinary public law by erasing the direct packet on an independent zero -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 350000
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

variable (nonce : ProbComp PluginNonce)

def noPacket (v : Visible p GT) : Visible p GT := (v.1,v.2.1,none)

theorem erase_packet (direct : Bool) :
    noPacket p <$> (expose p d <$> live p d e base nonce direct) =ᵈ
      expose p d <$> beforeDevice p d e base nonce := by
  unfold live staged beforeDevice
  simp only [bind_assoc,bind_map_left,map_bind,Functor.map_map,map_pure]
  refine EvalDistEq.bind_right _ fun x => ?_
  refine EvalDistEq.bind_right _ fun i => ?_
  refine (EvalDistEq.bind_right _ (fun o => ?_)).trans
    (EvalDistEq.bind_const _ _)
  exact EvalDistEq.map_const (submit p i e x.2.1 (o.map (dataOf p d i)))
    (PS.publicKey p.base x.1,i,(none : Option ((S).Packet × Cache H A)))

abbrev withMaskCoin (v : ProbComp (Visible p GT)) : ProbComp (BLSScalar × Visible p GT) :=
  do
    let a ← $ᵗ BLSScalar
    let z ← v
    pure (a,z)

def applyMask (z : BLSScalar × Visible p GT) : Visible p GT :=
  if z.1 = 0 then noPacket p z.2 else z.2

local notation "active" => expose p d <$> live p d e base nonce true

theorem standard_visible :
    applyMask p <$> withMaskCoin p (active) =ᵈ
      expose p d <$> live p d e base nonce false := by
  refine EvalDistEq.trans ?_ ((live_mixture p d e base nonce).map (expose p d)).symm
  simp only [withMaskCoin,map_bind,map_pure]
  refine EvalDistEq.bind_right _ fun a => ?_
  by_cases ha : a = 0
  · simp only [applyMask,ha,ite_true]
    simpa only [map_eq_bind_pure_comp,Function.comp_def] using erase_packet p d e base nonce true
  · simp only [applyMask,ite_eq_right ha,bind_pure]
    exact EvalDistEq.rfl

end DeviceBinding.PSFour.Typed.Six
