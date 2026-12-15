-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmContinuation

/-! # The exact mask penalty applies only when BBS returned a packet

Condition on the outcome of the prefix. Both laws preserve that
table. The event used below is directly visible in the wallet output. -/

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

open Credential.Session MeasureTheory
variable (h : 1 ≤ k)
local notation "Input" => Coins₂ × BbsDate.Config.Single.Result L N Msg

noncomputable def lastSlot (τ : PMTable) (masks : ProbComp Mask) (u : Input) : ProbComp Result₃ :=
  masks >>= C.finish p (opened w u.1) τ u.2

theorem direct_success (op : C.pm.scopePoint ≠ 0) (τ : PMTable) (u : Input)
    (somePair : u.2.1 ≠ none) :
    Pr{let z ← C.lastSlot p w τ (C.directMasks h) u}[z.1 ≠ none] = 1 := by
  apply prEvent_eq_one_of_forall_mem_support
  intro z hz
  rw [lastSlot,mem_support_bind_iff] at hz
  obtain ⟨m,hm,hz⟩ := hz
  obtain ⟨o,ho⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr somePair)
  simp only [finish,ho,pmAt,ite_eq_left (C.direct_kept h op m hm),mem_support_bind_iff,
    support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨_,_,rfl⟩ := hz
  simp

open Classical in
noncomputable def penalty (u : Input) : ℝ≥0∞ :=
  if u.2.1 = none then 0 else (blsOrder : ℝ≥0∞)⁻¹

theorem pointwise (op : C.pm.scopePoint ≠ 0) (τ : PMTable) (u : Input) :
    let a := C.lastSlot p w τ ($ᵗ Mask) u
    let b := C.lastSlot p w τ (C.directMasks h) u
    tv a b = penalty u ∧
    Pr{let z ← a}[z.1 = none] = Pr{let z ← b}[z.1 = none] + penalty u ∧
    Pr{let z ← b}[z.1 = none] = Pr{let z ← (pure u.2 : ProbComp (Result L N Msg))}[z.1 = none] := by
  classical
  dsimp only
  by_cases absent : u.2.1 = none
  · have K (masks : ProbComp Mask) :
        C.lastSlot p w τ masks u =ᵈ (pure (none,(u.2.2,τ)) : ProbComp Result₃) := by
      unfold lastSlot finish
      simp only [absent]
      exact EvalDistEq.bind_const _ _
    let : MeasurableSpace (View L N k Msg) := ⊤
    unfold tv
    rw [measureETVDist_congr (K _) (K _),measureETVDist_self,(K _).prEvent_eq,
      (K _).prEvent_eq]
    simp [penalty,absent]
  · have pass := C.direct_success p w h op τ u absent
    have mix : C.lastSlot p w τ ($ᵗ Mask) u =ᵈ
        PMDirect.mix BLSScalar (none,(u.2.2,τ)) (C.lastSlot p w τ (C.directMasks h) u) :=
      C.split_finish p (opened w u.1) h τ u.2
    have no : Pr{let z ← C.lastSlot p w τ (C.directMasks h) u}[z.1 = none] = 0 :=
      (prEvent_eq_zero_iff _ _).mpr (fun z hz => (prEvent_eq_one_iff _ _).mp pass z hz)
    let : MeasurableSpace (View L N k Msg) := ⊤
    have dst := PMDirect.mix_tv (F := BLSScalar) (none,(u.2.2,τ)) _ _ (fun h => h rfl) pass
    have prob := PMDirect.exceptional (F := BLSScalar) (none,(u.2.2,τ)) _ _ (fun h => h rfl) pass
    simp only [ne_eq,not_not,ZMod.card] at prob
    rw [ZMod.card] at dst
    rw [penalty,ite_eq_right absent]
    refine ⟨(measureETVDist_congr mix EvalDistEq.rfl).trans dst,?_,?_⟩
    · rw [mix.prEvent_eq,prob,no,zero_add]
    · simp [no,absent]

end DeviceBinding.BbsDatePm.Config
