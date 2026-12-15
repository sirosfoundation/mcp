-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnScalarAverage
import DeviceBinding.PSFourOwnProposedOut
import DeviceBinding.PSFourOwnUncutLaw

import Socket.Credential.OptionalRelease

/-! # Compare the authenticating scalar proof and its two predicates on actual release -/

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

/-- A public comparison of the actual released authentication packet and
both predicates, including each scalar key and reply. The mixed padding,
device transcript and remaining table are outside this projection. -/
theorem scalar_distance
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (salt : ∀ i ∈ support nonce, SaltBound p i) :
    tv (released p d e base nonce direct) (released p d' e base nonce direct) ≤
      3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  refine released_fee p d e base nonce direct d' salt _ ?_
  intro i hi k v
  let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
  let w' := (C₃).toConfig.issuedHolder base (rawMessages d') k v
  have ra : w.record = rawMessages d := by simp only [w,PSDate.Config.issuedHolder]
  have rb : w'.record = rawMessages d' := by simp only [w',PSDate.Config.issuedHolder]
  obtain ⟨ok,pk⟩ := scalarEligible p d i e base k v
  obtain ⟨ok',pk'⟩ := scalarEligible p d' i e base k v
  have same := uncut_same p i e base w w' direct gen ok ok' (pk.trans pk'.symm)
  let : MeasurableSpace (Option (ScalarView GT)) := ⊤
  refine (measureETVDist_congr (proposed_out p d i e w direct ra ok).symm
    (proposed_out p d' i e w' direct rb ok').symm).trans_le ?_
  have step (z : Decision GT) : eraseIfStopped z = none ∨ eraseIfStopped z = z.2 := by
    unfold eraseIfStopped
    split <;> simp
  exact optionalRelease (proposed p d i e w direct) Prod.snd eraseIfStopped
    (proposed p d' i e w' direct) Prod.snd eraseIfStopped
    ((proposed_raw p d i e w direct).trans
      (same.trans (proposed_raw p d' i e w' direct).symm))
    (fun z _ => step z) (fun z _ => step z) _
    (proposal_charge p d i e w direct (salt i hi))
    (proposal_charge p d' i e w' direct (salt i hi))

end DeviceBinding.PSFour.Typed.Six
