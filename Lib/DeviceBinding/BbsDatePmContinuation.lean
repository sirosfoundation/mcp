-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmSimulate
import DeviceBinding.PMDirectMix

/-! # One public continuation for either mask policy

A successful pair output keeps its exact packet and cache. If that
output is absent, PM does nothing, regardless of the mask policy. -/

namespace DeviceBinding.BbsDatePm.Config
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {L N U k : ℕ} {Msg : Type} (C : Config L N k Msg)
  (p : C.toConfig.Single U) (w : Witness BLSScalar BlsG1 U N)
local notation "Mask" => Pseudonym.Openings BLSScalar k
local notation "PairView" => BbsDate.Decorated (BbsDate.Packet L N Msg)
local notation "Triple" => Decorated (Packet L N k Msg)
open BbsDate.Config.Single
local notation "Coins₂" => BbsDate.Config.Single.Coins N
local notation "Result₃" => View L N k Msg
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "B" => BbsDate.setting (C.toConfig.ports e) C.toConfig.check
local notation "V" => setting (C.ports e) C.check

variable (h : 1 ≤ k) (direct : Bool)
local notation "PairResult" => BbsDate.Config.Single.Result L N Msg

noncomputable def sampler : ProbComp Mask :=
  if direct then C.directMasks h else $ᵗ Mask

noncomputable def attach (ny : BlsG1) (τ : PMTable) (z : PairResult) :
    ProbComp Result₃ :=
  match z.1 with
  | none => pure (none,(z.2,τ))
  | some o =>
    let next := C.directAttach h o ny (z.2,τ)
    if direct then next else PMDirect.mix BLSScalar (none,(z.2,τ)) next

theorem attach_law (ok : C.ValidSeed p w) (τ : PMTable) (z : PairResult)
    (ready : ∀ o, z.1 = some o → C.Aligned p w o ∧
      ∀ m, τ (C.address o (C.nym p w) m) = none) :
    (C.sampler h direct >>= C.finish p w τ z) =ᵈ
      C.attach h direct (C.nym p w) τ z := by
  cases hs : z.1 with
  | none =>
    unfold finish
    simp only [attach,hs]
    exact EvalDistEq.bind_const _ _
  | some o =>
    obtain ⟨al,clear⟩ := ready o hs
    have H : (C.directMasks h >>= C.finish p w τ z) =ᵈ
        C.directAttach h o (C.nym p w) (z.2,τ) := by
      unfold finish
      simp only [hs]
      exact C.direct_sim p w h o _ ok al clear
    cases direct
    · refine (C.split_finish p w h τ z).trans ?_
      simp only [attach,hs,Bool.false_eq_true,ite_false,PMDirect.mix]
      refine EvalDistEq.bind_right _ fun a => ?_
      split
      · exact EvalDistEq.rfl
      · exact H
    · simp only [attach,hs,ite_true]
      exact H

end DeviceBinding.BbsDatePm.Config
