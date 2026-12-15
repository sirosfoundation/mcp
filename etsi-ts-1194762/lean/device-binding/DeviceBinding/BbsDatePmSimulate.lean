-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePmDirect

/-! # A public PM continuation for BBS under one fresh PM lookup

The blinding vector need not be disclosed. The simulated response
fixes the exact address at which the wide answer is installed. -/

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
variable (o : BbsDate.Decorated (BbsDate.Packet L N Msg)) (ny : BlsG1)
    (τ : State)

noncomputable def render (c : FieldWord) (r : Mask) : Result₃ :=
  let s := C.pmStatement o ny
  let f := (C.pm.fs C.pg).firstMsg s (scalarAnswer c,r)
  (some (join o ny c r),(τ.1,Function.update τ.2 (C.pm.payload s f) (some c)))

noncomputable def directAttach : ProbComp Result₃ := do
  let c ← $ᵗ FieldWord
  let r ← $ᵗ Draw
  pure (C.render o ny τ c (PMDirect.publicResponse (C.pm.native (C.pmStatement o ny))
    h (scalarAnswer c) r))

variable (ok : C.ValidSeed p w) (al : C.Aligned p w o)
include ok al

theorem fresh_pm (m : Mask) (good : C.keep m = true)
    (fresh : τ.2 (C.address o (C.nym p w) m) = none) :
    C.pmAt p w o m τ =
      (do
        let c ← $ᵗ FieldWord
        pure (C.render o (C.nym p w) τ c
          (Pseudonym.responseShift (scalarAnswer c) (C.seedOpen p w) m))) := by
  rw [pmAt,ite_eq_left good,roStep_run_fresh _ _ fresh,bind_map_left]
  refine bind_congr fun c => ?_
  have eq : (C.pm.fs C.pg).firstMsg (C.pmStatement o (C.nym p w))
      (scalarAnswer c,Pseudonym.responseShift (scalarAnswer c) (C.seedOpen p w) m) =
      C.firstPm o (C.nym p w) m :=
    Pseudonym.recompute_honest C.pg _ _ m (C.validWitness p w o ok al) _
  unfold render
  dsimp only
  rw [eq]
  rfl

theorem direct_sim (clear : ∀ m, τ.2 (C.address o (C.nym p w) m) = none) :
    (C.directMasks h >>= fun m => C.pmAt p w o m τ) =ᵈ
      C.directAttach h o (C.nym p w) τ := by
  rw [directMasks,bind_map_left]
  have hw := C.validWitness p w o ok al
  have K (r : Draw) : C.keep (PMDirect.mask h C.pm.scopeScalar r) = true :=
    C.direct_kept h ok.op _ (by rw [directMasks,support_map]; exact ⟨r,by simp,rfl⟩)
  simp_rw [C.fresh_pm p w o τ ok al _ (K _) (clear _)]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right ($ᵗ FieldWord) fun c => ?_
  have law := (PMDirect.response_law C.pg _ h hw (scalarAnswer c)).map
    (C.render o (C.nym p w) τ c)
  rw [Functor.map_map,Functor.map_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp] at law
  exact law

end DeviceBinding.BbsDatePm.Config
