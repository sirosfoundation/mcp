-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmSound
import DeviceBinding.PSDateWallet

/-! # A typed PS, DATE and polynomial wallet

The wallet uses one opening tape, including on overlapping wires.
A pseudonym mask with identity second point returns no packet before
any query. Registration validity is separate from this random abort. -/

namespace DeviceBinding.PSDatePm

open Star Socket Socket.Credential AcceptedTranscript

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

namespace Config

variable {L N D k : ℕ} {Msg : Type} (C : Config L N D k Msg)
local notation "Output" => Packet L N D k Msg
local notation "Decor" => Family.Decorated 2 Output
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

open AcceptedTranscript.G2 OracleComp OracleSpec ENNReal
open PSDate (Holder)

structure Tape where
  two : C.toConfig.Tape
  mask : Pseudonym.Openings BLSScalar k

variable (w : Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)
    (t : C.Tape) (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))

def nym := C.polynomial (C.toConfig.fullVector w)

structure Valid : Prop where
  pair : C.toConfig.Valid w e
  admitted : C.admits w.record
  count : 1 ≤ k
  op : C.pm.scopePoint ≠ 0
  bp : C.pm.basePoint ≠ 0
  nz : C.nym w ≠ 0
  diff : C.nym w ≠ C.pm.basePoint

def pmStatement : PolynomialPseudonymPortStatement k :=
  ⟨(C.toConfig.coreStatement w nonce digest t.two).commitments ∘ C.pm.positions,
    C.nym w,digest,nonce⟩

def pmOpening : Pseudonym.Openings BLSScalar k :=
  fun i => (C.toConfig.fullVector w (C.pos (C.pm.positions i)),t.two.opening (C.pm.positions i))

theorem validWitness (hw : C.Valid e w) :
    Pseudonym.ValidWitness C.pg (C.pm.native (C.pmStatement w nonce digest t)) (C.pmOpening w t) :=
  ⟨⟨hw.count,C.pm.countBound,hw.op,hw.bp,hw.nz,hw.diff⟩,C.seedRule _ hw.admitted,
    Prod.ext rfl (Pseudonym.weighted_sum_eq_polynomial _ _)⟩

def second (mask : Pseudonym.Openings BLSScalar k) :=
  ∑ i, (mask i).1 • (C.pm.scopeScalar ^ i.val • C.pm.scopePoint)

def keep (mask : Pseudonym.Openings BLSScalar k) : Bool := decide (C.second mask ≠ 0)

def pmFirst : Pseudonym.First BlsG1 k :=
  Pseudonym.representation C.pg (C.pm.native (C.pmStatement w nonce digest t)) t.mask

def words (a b c : FieldWord) : Fin 3 → FieldWord :=
  Fin.cases a (fun _i => Fin.cases (motive := fun _ : Fin 2 => FieldWord) b (fun _ => c) _i)

def embed : PSDate.Address GT L N D → Address GT L N D
  | .inl core => .inl core
  | .inr text => .inr (0,text)

def queries : Fin 3 → Address GT L N D :=
  let q := C.toConfig.queries w nonce digest t.two e cyclic
  let p := C.pm.payload (C.pmStatement w nonce digest t) (C.pmFirst w nonce digest t)
  Fin.cases (embed (q 0)) (fun i => Fin.cases (motive := fun _ : Fin 2 => Address GT L N D)
    (embed (q 1)) (fun _ => .inr (1,p)) i)

def answer (ω : Fin 3 → FieldWord) : Decor :=
  let a := C.toConfig.answer w nonce digest t.two cyclic (fun i => ω i.castSucc)
  let c := scalarAnswer (ω 2)
  (⟨a.1,C.nym w,c,Pseudonym.responseShift c (C.pmOpening w t) t.mask⟩,ω)

theorem readback (ok : C.Valid e w) (ω : Fin 3 → FieldWord) (i : Fin 3) :
    (C.setting e).hashOf i (C.answer w nonce digest t cyclic ω) =
      C.queries e w nonce digest t cyclic i := by
  have two := C.toConfig.readback w nonce digest t.two e cyclic ok.pair (fun i => ω i.castSucc)
  fin_cases i
  · exact congrArg embed (two 0)
  · exact congrArg embed (two 1)
  · let s := C.pmStatement w nonce digest t
    exact congrArg (fun h => Sum.inr (1,C.pm.payload s h))
      (Pseudonym.recompute_honest C.pg (C.pm.native s) (C.pmOpening w t) t.mask
        (C.validWitness e w nonce digest t ok) (scalarAnswer (ω 2)))

theorem passes (ok : C.Valid e w) (good : C.keep t.mask = true) (ω : Fin 3 → FieldWord) :
    (C.setting e).accepts (C.answer w nonce digest t cyclic ω) ω = true := by
  have two := C.toConfig.passes w nonce digest t.two e cyclic ok.pair (fun i => ω i.castSucc)
  rw [StarSetting.accepts,Bool.and_eq_true,List.all_eq_true] at two
  rw [StarSetting.accepts,Bool.and_eq_true]
  refine ⟨rfl,List.all_eq_true.mpr (fun i _ => ?_)⟩
  fin_cases i
  · exact two.2 0 (by simp)
  · exact two.2 1 (by simp)
  · let s := C.pmStatement w nonce digest t
    let hw := C.validWitness e w nonce digest t ok
    let c := scalarAnswer (ω 2)
    let wpm := C.pmOpening w t
    refine (compactScalarWordFS_accepts (C.pm.fs C.pg) s
      (c,Pseudonym.responseShift c wpm t.mask) (ω 2)).trans ?_
    rw [← scalarAnswer_val (ω 2), C.pm.accepts]
    have first := congrArg Prod.snd
      (Pseudonym.recompute_honest C.pg (C.pm.native s) wpm t.mask hw c)
    change (Pseudonym.representation C.pg (C.pm.native s) _ - _ • (C.pm.native s).target).2 = _ at first
    have V : (C.pm.native s).valid := hw.1
    simp only [CompactFS.accepts,Pseudonym.fs,first,V,true_and,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨of_decide_eq_true good,decide_eq_true rfl⟩

def wallet (oracle : Address GT L N D → FieldWord) : Option Decor :=
  if C.keep t.mask then
    some (C.answer w nonce digest t cyclic (oracle ∘ C.queries e w nonce digest t cyclic))
  else none

theorem wallet_ok (ok : C.Valid e w) (oracle : Address GT L N D → FieldWord) {o : Decor}
    (ho : C.wallet e w nonce digest t cyclic oracle = some o) :
    (C.setting e).accepts o (fun i => oracle ((C.setting e).hashOf i o)) = true ∧
    o.1.issuer = w.key ∧ o.1.nonce = nonce ∧ o.1.nym = C.nym w := by
  unfold wallet at ho
  split at ho
  next good =>
    have eq := Option.some.inj ho
    subst o
    let ω := oracle ∘ C.queries e w nonce digest t cyclic
    have E : (fun i => oracle ((C.setting e).hashOf i (C.answer w nonce digest t cyclic ω))) = ω :=
      funext fun i => congrArg oracle (C.readback e w nonce digest t cyclic ok ω i)
    exact ⟨(congrArg ((C.setting e).accepts (C.answer w nonce digest t cyclic ω)) E).trans
      (C.passes e w nonce digest t cyclic ok good ω),rfl,rfl,rfl⟩
  next => contradiction

theorem abort_le (ok : C.Valid e w) :
    Pr{let mask ← $ᵗ Pseudonym.Openings BLSScalar k}[C.keep mask ≠ true] ≤
      (blsOrder : ℝ≥0∞)⁻¹ := by
  let a : Pseudonym.Openings BLSScalar k := fun i =>
    (C.toConfig.fullVector w (C.pos (C.pm.positions i)),0)
  let s : Pseudonym.Statement BLSScalar BlsG1 k :=
    ⟨C.pm.scopePoint,C.pm.scopeScalar,C.pm.basePoint,0,C.nym w⟩
  let T := (LinearMap.snd BLSScalar (Fin k → BlsG1) BlsG1).comp (Pseudonym.representation C.pg s)
  have ne : T a ≠ 0 := by
    have eq : T a = C.nym w := Pseudonym.weighted_sum_eq_polynomial s (fun j => (a j).1)
    exact ne_of_eq_of_ne eq ok.nz
  refine (prEvent_mono _ _ (fun b => T b = 0) (fun b fail => ?_)).trans ?_
  · by_contra hb
    exact fail (decide_eq_true (show C.second b ≠ 0 from hb))
  · simpa only [ZMod.card] using Pseudonym.uniform_linear_fiber_le T a ne 0

end Config

end DeviceBinding.PSDatePm
