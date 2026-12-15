-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnUncut
import DeviceBinding.PSFourOwnCharge

/-! # Couple a scalar proposal to the actual dependent device decision -/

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
variable (w : PSDate.Holder 6 RawIssuerMessage) (direct : Bool)
abbrev Decision (GT : Type) := Bool × Option (ScalarView GT)
def eraseIfStopped (z : Decision GT) : Option (ScalarView GT) := if z.1 then z.2 else none

/-- An analysis coupling. Even on a mask stop we draw an unobserved device
bit. Nothing in this coupling adds calls to the wallet or its log. -/
noncomputable def proposed : ProbComp (Decision GT) := do
  let t ← tapes p direct
  let b ← deviceBit p d n t
  Prod.mk b <$> (C₃).fresh e w n ((C₃).onTape w (hashVector p) t) p.cyclic t

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem proposed_raw :
    Prod.snd <$> proposed p d n e w direct =ᵈ uncut p n e w direct := by
  simp only [proposed,uncut,map_bind,Functor.map_map]
  refine EvalDistEq.bind_right _ fun t => ?_
  simp only [id_map']
  exact EvalDistEq.bind_const _ _

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem proposal_charge (salt : SaltBound p n) :
    Pr{let z ← proposed p d n e w direct}[eraseIfStopped z ≠ z.2] ≤
      3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  refine (prEvent_mono _ _ (fun z => z.1 = false) ?_).trans ?_
  · rintro ⟨b,y⟩ h
    cases b
    · rfl
    · exact (h rfl).elim
  unfold proposed
  apply Socket.prEvent_bind_le_of_support
  intro t _
  have law : Prod.fst <$> (deviceBit p d n t >>= fun b =>
      Prod.mk b <$> (C₃).fresh e w n ((C₃).onTape w (hashVector p) t) p.cyclic t) =ᵈ
      deviceBit p d n t := by
    rw [map_bind,← bind_pure (deviceBit p d n t)]
    simp only [bind_pure,Functor.map_map]
    refine EvalDistEq.trans ?_ (show deviceBit p d n t >>= pure =ᵈ deviceBit p d n t by rw [bind_pure])
    exact EvalDistEq.bind_right _ fun b => EvalDistEq.map_const _ b
  have E := law.prEvent_eq (· = false)
  rw [prEvent_map] at E
  exact E.trans_le (device_fee p d n t salt)

end DeviceBinding.PSFour.Typed.Six
