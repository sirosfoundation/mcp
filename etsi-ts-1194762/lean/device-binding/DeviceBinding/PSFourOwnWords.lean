-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnScalar

/-! # Project the scalar words of three padded mixed challenge replies -/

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

abbrev ScalarPacket := PSDatePm.Packet 6 6 0 1 RawIssuerMessage
abbrev ScalarView (GT : Type) := PSDatePm.Config.View GT 6 6 0 1 RawIssuerMessage
local notation "C₃" => scalar p
variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (scalar p).Tape)
local notation "tag" => PSDatePm.Config.onTape (scalar p) w (hashVector p) t
def triple (a b c : FieldWord) : ScalarView GT :=
  ((C₃).answer w n tag t p.cyclic (PSDatePm.Config.words a b c),
    (C₃).queries e w n tag t p.cyclic)

noncomputable def threeWords : ProbComp (ScalarView GT) := do
  let a ← $ᵗ FieldWord
  let b ← $ᵗ FieldWord
  let c ← $ᵗ FieldWord
  pure (triple p n e w t a b c)

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem padded_three :
    (do let a ← $ᵗ A
        let b ← $ᵗ A
        let c ← $ᵗ A
        pure (triple p n e w t a.1 b.1 c.1)) =ᵈ threeWords p n e w t := by
  have one : Prod.fst <$> ($ᵗ A) =ᵈ ($ᵗ FieldWord) :=
    uniform_projection_of_equiv (Equiv.refl A)
  unfold threeWords
  refine EvalDistEq.trans ?_ (one.bind_left _)
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun a => ?_
  refine EvalDistEq.trans ?_ (one.bind_left _)
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun b => ?_
  refine EvalDistEq.trans ?_ (one.bind_left _)
  rw [bind_map_left]

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem fresh_at :
    (C₃).fresh e w n tag p.cyclic t =ᵈ
      (if (C₃).keep t.mask then some <$> threeWords p n e w t
       else (pure none : ProbComp (Option (ScalarView GT)))) := by
  unfold PSDatePm.Config.fresh threeWords
  by_cases keep : (C₃).keep t.mask = true
  · simp only [keep,ite_true,map_bind,map_pure]
    exact EvalDistEq.rfl
  · simp only [keep,Bool.false_eq_true,ite_false]
    iterate 2 refine EvalDistEq.trans (EvalDistEq.bind_const _ _) ?_
    exact EvalDistEq.bind_const _ _

end DeviceBinding.PSFour.Typed.Six
