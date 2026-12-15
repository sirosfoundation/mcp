-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmCompleteness
import DeviceBinding.PMDirectSplit

/-! # A direct polynomial sampler on the same BBS wallet

This changes the PM draw only. The identity commitment and BBS
response failures remain part of the honest experiment. -/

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

local notation "Draw" => PMDirect.Coins BLSScalar k
noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _
variable (h : 1 ≤ k)

noncomputable def directMasks : ProbComp Mask :=
  PMDirect.mask h C.pm.scopeScalar <$> ($ᵗ Draw)

theorem direct_kept (op : C.pm.scopePoint ≠ 0) (m : Mask)
    (hm : m ∈ support (C.directMasks h)) : C.keep m = true := by
  rw [directMasks,support_map] at hm
  obtain ⟨r,_,rfl⟩ := hm
  let s : Pseudonym.Statement BLSScalar BlsG1 k :=
    ⟨C.pm.scopePoint,C.pm.scopeScalar,C.pm.basePoint,0,0⟩
  apply decide_eq_true
  exact PMDirect.nonzero C.pg s h r op

theorem badMask (m : Mask) (z : PMDirect.value C.pm.scopeScalar m = 0) :
    C.keep m ≠ true := by
  let s : Pseudonym.Statement BLSScalar BlsG1 k :=
    ⟨C.pm.scopePoint,C.pm.scopeScalar,C.pm.basePoint,0,0⟩
  have E : C.second m = PMDirect.value C.pm.scopeScalar m • C.pm.scopePoint :=
    PMDirect.second C.pg s m
  rw [z,zero_smul] at E
  simp [keep,E]

theorem split_finish (τ : PMTable) (z : Result L N Msg) :
    (($ᵗ Mask) >>= C.finish p w τ z) =ᵈ
      (do
        let a ← $ᵗ BLSScalar
        if a = 0 then pure (none,(z.2,τ))
        else C.directMasks h >>= C.finish p w τ z) := by
  refine (PMDirect.split_law h C.pm.scopeScalar (C.finish p w τ z) (pure (none,(z.2,τ)))
    (fun m zero => ?_)).trans ?_
  · unfold finish
    split
    · exact EvalDistEq.rfl
    · rw [pmAt,ite_eq_right (C.badMask m zero)]
  · simp only [directMasks,bind_map_left]
    exact EvalDistEq.rfl

theorem directComplete (reg : ∀ v, (p.install v).Registered) (x : BLSScalar)
    (ok : p.Eligible w x) (seed : C.ValidSeed p w) :
    Pr{let z ← C.attempt p w (C.directMasks h) empty}[¬ C.Verified e z] ≤ allowance U N := by
  refine (C.bound p w e reg x ok seed _).trans ?_
  rw [(prEvent_eq_zero_iff _ _).mpr (fun m hm => not_not.mpr (C.direct_kept h seed.op m hm)),add_zero]

end DeviceBinding.BbsDatePm.Config
