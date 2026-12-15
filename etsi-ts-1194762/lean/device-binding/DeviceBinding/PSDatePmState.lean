-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmPrior

/-! # Completeness and cache invariants for the three-entry wallet

An arbitrary prior table is allowed, including an occupied cell on
every address the wallet happens to read. Correctness is evaluated
on the table that actually remains. -/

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

variable (w : Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1)) (base : BlsG1)

local notation "Addr" => Address GT L N D
local notation "Cache₃" => Table GT L N D
local notation "V" => View GT L N D k Msg
local notation "Q" => C.queries e w nonce digest
local notation "A" => C.answer w nonce digest
local notation "Trial" => Result GT L N D k Msg

def Preserves (c d : Cache₃) := ∀ j a, c j = some a → d j = some a

def Grows (c d : Cache₃) (m : ℕ) := ∀ n, CacheSize c n → CacheSize d (n+m)

omit [AddCommGroup GT] [Module BLSScalar GT] in
theorem grows_three (c d : Cache₃) (x y z : Addr)
    (other : ∀ j, j ≠ x → j ≠ y → j ≠ z → d j = c j) : Grows c d 3 := by
  intro n hn
  obtain ⟨l,len,covered⟩ := hn
  refine ⟨x :: y :: z :: l,by simp; omega,?_⟩
  intro j hj
  simp only [List.mem_cons]
  by_cases a : j = x
  · exact .inl a
  by_cases b : j = y
  · exact .inr (.inl b)
  by_cases m : j = z
  · exact .inr (.inr (.inl m))
  rw [other j a b m] at hj
  exact .inr (.inr (.inr (covered j hj)))

variable [DecidableEq (Address GT L N D)] (start : Table GT L N D)

def Correct (z : Trial) : Prop :=
  Preserves start z.2 ∧ Grows start z.2 3 ∧
  match z.1 with
  | none => z.2 = start
  | some v => (C.setting e).accepts v.1 v.1.2 = true ∧
      (∀ i, (C.setting e).hashOf i v.1 = v.2 i ∧ z.2 (v.2 i) = some (v.1.2 i)) ∧
      (∀ i, C.InScope nonce digest (v.2 i)) ∧
      ∀ j, j ≠ v.2 0 → j ≠ v.2 1 → j ≠ v.2 2 → z.2 j = start j

omit [DecidableEq (Address GT L N D)] in
theorem Correct.outside {z : Trial} (correct : C.Correct e nonce digest start z)
    (x : Addr) (other : ¬ C.InScope nonce digest x) : z.2 x = start x := by
  have h := correct.2.2
  cases ho : z.1 with
  | none =>
    rw [ho] at h
    exact congrFun h x
  | some v =>
    rw [ho] at h
    exact h.2.2.2 _ (fun eq => other (eq.symm ▸ h.2.2.1 0))
      (fun eq => other (eq.symm ▸ h.2.2.1 1)) (fun eq => other (eq.symm ▸ h.2.2.1 2))

theorem after_ok (ok : C.Valid e w) {z : Trial}
    (h : z ∈ support (C.threeRead e w nonce digest cyclic start)) :
    C.Correct e nonce digest start z := by
  rw [threeRead,mem_support_bind_iff] at h
  obtain ⟨t,_,h⟩ := h
  obtain ⟨_,abort,pres,accepted⟩ := C.read_support e w nonce digest cyclic ok start t h
  refine ⟨pres,?_⟩
  cases ho : z.1 with
  | none =>
    rw [abort ho]
    exact ⟨fun n h => h.mono (Nat.le_add_right _ _),rfl⟩
  | some v =>
    obtain ⟨pass,eq,read,other⟩ := accepted v ho
    refine ⟨grows_three _ _ _ _ _ other,pass,read,?_,other⟩
    rw [eq]
    exact C.query_inScope e w nonce digest cyclic t

theorem sim_ok (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) {z : Trial}
    (h : z ∈ support (C.simulateAfter e cyclic base start (C.visible w nonce digest))) :
    C.Correct e nonce digest start z := by
  have H := C.stopped e w nonce digest cyclic base start gen ok
  have hh : Pr{let x ← C.simulateAfter e cyclic base start (C.visible w nonce digest)}[
      C.Correct e nonce digest start x] = 1 := by
    rw [← H.prEvent_eq,prEvent_eq_one_iff]
    intro x hx
    rw [support_map] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    unfold Session.defaultOn Session.censor
    split
    · exact ⟨fun _ _ h => h,fun _ h => h.mono (Nat.le_add_right _ _),rfl⟩
    · exact C.after_ok e w nonce digest cyclic start ok ha
  exact (prEvent_eq_one_iff _ _).mp hh z h

/-- An acceptance includes verification using the returned table.
The sender does not get to pick the challenge words. -/
def Success (z : Trial) : Prop :=
  ∃ v, z.1 = some v ∧ (C.setting e).accepts v.1 v.1.2 = true ∧
    ∀ i, z.2 ((C.setting e).hashOf i v.1) = some (v.1.2 i)

theorem succeeds_iff (ok : C.Valid e w) (t : C.Tape) {z : Trial}
    (hz : z ∈ support (C.readPacket e w nonce digest cyclic start t)) :
    C.Success e z ↔ C.keep t.mask = true := by
  obtain ⟨none,_,_,release⟩ := C.read_support e w nonce digest cyclic ok start t hz
  constructor
  · rintro ⟨v,hv,_⟩
    by_contra bad
    exact Option.some_ne_none v (hv.symm.trans (none.mpr bad))
  intro good
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (mt none.mp (not_not.mpr good))
  obtain ⟨pass,_,actual,_⟩ := release v hv
  refine ⟨v,hv,pass,fun i => ?_⟩
  rw [(actual i).1]
  exact (actual i).2

theorem failure_eq (ok : C.Valid e w) :
    Pr{let z ← C.threeRead e w nonce digest cyclic start}[¬ C.Success e z] =
      Pr{let m ← $ᵗ Pseudonym.Openings BLSScalar k}[C.keep m ≠ true] := by
  have E : (fun z => ¬C.Success e z) <$> C.threeRead e w nonce digest cyclic start =ᵈ
      (fun t => C.keep t.mask ≠ true) <$> C.tapes := by
    rw [threeRead,map_bind,map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun t => ?_
    exact constant_on _ _ _ (fun z hz =>
      propext (not_congr (C.succeeds_iff e w nonce digest cyclic start ok t hz)))
  have F : (fun t => C.keep t.mask ≠ true) <$> C.tapes =ᵈ
      (fun m => C.keep m ≠ true) <$> ($ᵗ Pseudonym.Openings BLSScalar k) := by
    simp only [tapes,map_bind,map_pure]
    rw [map_eq_bind_pure_comp]
    exact EvalDistEq.bind_const _ _
  simpa only [prEvent_map,id] using (E.trans F).prEvent_eq id

theorem reliability (ok : C.Valid e w) :
    Pr{let z ← C.threeRead e w nonce digest cyclic start}[¬ C.Success e z] ≤
      (blsOrder : ℝ≥0∞)⁻¹ :=
  (C.failure_eq e w nonce digest cyclic start ok).trans_le (C.abort_le e w ok)

end Config

end DeviceBinding.PSDatePm
