-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDatePmAligned

/-! # The pseudonym step on one retained pair output

The third slot uses an actual lazy read after BBS and DATE. A bad mask
is visible as abort with the pre-existing two cells still present.
The three-cell table is the disjoint union of the two typed parts. -/

namespace DeviceBinding.BbsDatePm.Config
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
variable {L N U k : ℕ} {Msg : Type} (C : Config L N k Msg)
  (p : C.toConfig.Single U) (w : Witness BLSScalar BlsG1 U N)
local notation "Mask" => Pseudonym.Openings BLSScalar k
local notation "PairView" => BbsDate.Decorated (BbsDate.Packet L N Msg)
local notation "Triple" => Decorated (Packet L N k Msg)

variable (o : BbsDate.Decorated (BbsDate.Packet L N Msg)) (z : BlsG1)
    (mask : Pseudonym.Openings BLSScalar k)

abbrev View (L N k : ℕ) (Msg : Type) := Option (Decorated (Packet L N k Msg)) × State
def firstPm : Pseudonym.First BlsG1 k :=
  Pseudonym.representation C.pg (C.pm.native (C.pmStatement o z)) mask

def address : ByteArray := C.pm.payload (C.pmStatement o z) (C.firstPm o z mask)

def response (c : FieldWord) : Triple :=
  join o (C.nym p w) c (Pseudonym.responseShift (scalarAnswer c) (C.seedOpen p w) mask)

def pmAt (σ : State) : ProbComp (View L N k Msg) :=
  if C.keep mask then do
    let a ← (roStep (C.address o (C.nym p w) mask)).run σ.2
    pure (some (C.response p w o mask a.1),(σ.1,a.2))
  else pure (none,σ)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "B" => BbsDate.setting (C.toConfig.ports e) C.toConfig.check
local notation "V" => setting (C.ports e) C.check

theorem readback (ok : C.ValidSeed p w) (al : C.Aligned p w o)
    (c : FieldWord) :
    let a := C.response p w o mask c
    (∀ i : Fin 2, (V).hashOf i.castSucc a = embed ((B).hashOf i o)) ∧
    (V).hashOf 2 a = .inr (1,C.address o (C.nym p w) mask) := by
  refine ⟨fun i => ?_,?_⟩
  · fin_cases i <;> rfl
  · let s := C.pmStatement o (C.nym p w)
    exact congrArg (fun h => Sum.inr (1,C.pm.payload s h))
      (Pseudonym.recompute_honest C.pg _ _ mask (C.validWitness p w o ok al) (scalarAnswer c))

theorem passes (ok : C.ValidSeed p w) (al : C.Aligned p w o)
    (pass : (B).accepts o o.2 = true)
    (good : C.keep mask = true) (c : FieldWord) :
    let a := C.response p w o mask c
    (V).accepts a a.2 = true := by
  rw [StarSetting.accepts,Bool.and_eq_true,List.all_eq_true] at pass
  dsimp only
  rw [StarSetting.accepts,Bool.and_eq_true]
  refine ⟨pass.1,List.all_eq_true.mpr (fun i _ => ?_)⟩
  fin_cases i
  · exact pass.2 0 (by simp)
  · exact pass.2 1 (by simp)
  · let s := C.pmStatement o (C.nym p w)
    let hw := C.validWitness p w o ok al
    let a := scalarAnswer c
    let op := C.seedOpen p w
    refine (compactScalarWordFS_accepts (C.pm.fs C.pg) s
      (a,Pseudonym.responseShift a op mask) c).trans ?_
    rw [← scalarAnswer_val c, C.pm.accepts]
    have first := congrArg Prod.snd
      (Pseudonym.recompute_honest C.pg (C.pm.native s) op mask hw a)
    change (Pseudonym.representation C.pg (C.pm.native s) _ - _ • (C.pm.native s).target).2 = _ at first
    have valid : (C.pm.native s).valid := hw.1
    simp only [CompactFS.accepts,Pseudonym.fs,first,valid,true_and,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨of_decide_eq_true good,decide_eq_true rfl⟩

end DeviceBinding.BbsDatePm.Config
