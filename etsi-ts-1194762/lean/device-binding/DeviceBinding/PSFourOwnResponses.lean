-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPredicateDistance

/-! # Reuse one credential for adaptive predicate-only observations with independent tables -/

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
abbrev Choice := PluginNonce × Bool
abbrev Window (State : Type) := Step State Unit Choice (Option PredicateView)
abbrev Responses (State : Type) := History State Unit Choice (Option PredicateView)

variable (d' : {s : P256Scalar // s ≠ 0})
    (w w' : PSDate.Holder 6 RawIssuerMessage)
    (rec₁ : w.record = rawMessages d) (rec₂ : w'.record = rawMessages d')
    (key : w'.key = w.key)

/-- Independent fresh wallet coins and a fresh empty logical table on
each request. The caller chooses its nonce and public mask policy. -/
noncomputable def fieldKernel : Kernel Choice Unit (Option PredicateView) :=
  fun i _ => (fun x => (x,())) <$> (tapes p i.2 >>= fieldBranch p d i.1 e w)

include rec₁ rec₂ key in
theorem field_kernel_tv (i : Choice) (salt : SaltBound p i.1) :
    tv (fieldKernel p d e w i ()) (fieldKernel p d' e w' i ()) ≤ 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Option PredicateView) := ⊤
  refine (Independent.distance_map (fun x => (x,())) _ _).trans ?_
  have law := (move_tape_law p (deltaBlind p d d') i.2).bind_left
    (fieldBranch p d' i.1 e w')
  rw [bind_map_left] at law
  refine (measureETVDist_congr EvalDistEq.rfl law.symm).trans_le ?_
  exact mix_tv _ _ _ (fun t => branch_fee p d i.1 e d' w w' rec₁ rec₂ key t salt)

include rec₁ rec₂ key in
theorem responses_tv {State : Type} (rs : List (Window State)) (init : State)
    (all : ∀ i, SaltBound p i) :
    tv (Session.run (fieldKernel p d e w) rs init ())
       (Session.run (fieldKernel p d' e w') rs init ()) ≤
         rs.length * (3 * (2 ^ 128 : ℝ≥0∞)⁻¹) := by
  refine (adaptive _ _ _ _ _).trans ?_
  induction rs generalizing init with
  | nil => exact zero_le
  | cons step tail ih =>
    rw [charge,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    refine average_le _ _ fun q _ => ?_
    exact add_le_add (field_kernel_tv p d e d' w w' rec₁ rec₂ key q.1 (all _))
      (average_le _ _ (fun out _ => ih _))

end DeviceBinding.PSFour.Typed.Six
