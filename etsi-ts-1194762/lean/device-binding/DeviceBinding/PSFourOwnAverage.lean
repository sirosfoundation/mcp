-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnObserved
import DeviceBinding.PSFourOwnMovedFresh

/-! # Public issuer and nonce averaging for the unfiltered observations -/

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
variable (nonce : ProbComp PluginNonce) (direct : Bool)
    (d' : {s : P256Scalar // s ≠ 0})
open Socket.Credential.Session MeasureTheory

/-- Average only over the actual common issuer, its fresh draw and
the nonce. The wallet branch condition is required for reached nonces. -/
theorem observed_fee (fee : ℝ≥0∞)
    (branch : ∀ i ∈ support nonce, ∀ w w' : PSDate.Holder 6 RawIssuerMessage,
      w.record = rawMessages d → w'.record = rawMessages d' → w'.key = w.key →
      tv (tapes p direct >>= fieldBranch p d i e w)
        (tapes p direct >>= fieldBranch p d' i e w') ≤ fee) :
    tv (observed p d e base nonce direct) (observed p d' e base nonce direct) ≤ fee := by
  let : MeasurableSpace Observed := ⊤
  refine (measureETVDist_congr (observed_eq p d e base nonce direct)
    (observed_eq p d' e base nonce direct)).trans_le ?_
  refine mix_tv _ _ _ fun k => ?_
  refine mix_tv _ _ _ fun v => ?_
  refine (weighted nonce nonce _ _ (fun _ => fee) ?_).trans ?_
  · intro i hi
    let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
    let w' := (C₃).toConfig.issuedHolder base (rawMessages d') k v
    have ra : w.record = rawMessages d := by simp only [w,PSDate.Config.issuedHolder]
    have rb : w'.record = rawMessages d' := by simp only [w',PSDate.Config.issuedHolder]
    have hk : w'.key = w.key := by simp only [w,w',PSDate.Config.issuedHolder]
    have hb := branch i hi w w' ra rb hk
    exact (postprocess (tapes p direct >>= fieldBranch p d i e w)
      (tapes p direct >>= fieldBranch p d' i e w')
      (fun y => pure (PS.publicKey p.base k,i,y))).trans hb
  · rw [same,zero_add]
    exact average_le _ _ fun _ _ => le_rfl

end DeviceBinding.PSFour.Typed.Six
