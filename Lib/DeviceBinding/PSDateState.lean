-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePrior

/-! # Prior table preservation, verification and exact cost of a simulator stop

A real wallet never drops a presentation. At a previously occupied
address the public simulator may drop it and retain the prior table.
This event is visible, so the distance to this particular simulator
is exactly its probability. -/

namespace DeviceBinding.PSDate.Config

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT : Type} (C : Config L N D Msg)

local notation "Cache₂" => Table GT L N D
local notation "Transcript" => View GT L N D Msg
local notation "Addr" => Address GT L N D

local notation "Output" => Result GT L N D Msg

def Preserves (c d : Cache₂) := ∀ j a, c j = some a → d j = some a

def Grows (c d : Cache₂) (m : ℕ) := ∀ k, CacheSize c k → CacheSize d (k+m)

theorem grows_two (c d : Cache₂) (x y : Addr)
    (other : ∀ j, j ≠ x → j ≠ y → d j = c j) : Grows c d 2 := by
  intro k hk
  obtain ⟨l,len,covered⟩ := hk
  refine ⟨x :: y :: l,by simp [Nat.add_comm]; omega,?_⟩
  intro j hj
  by_cases a : j = x
  · exact List.mem_cons.mpr (.inl a)
  by_cases b : j = y
  · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl b)))
  rw [other j a b] at hj
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (covered j hj))

variable [DecidableEq (Address GT L N D)]
variable [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (w : Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)

local notation "Q" => C.queries w nonce digest

variable (base : BlsG1) (start : Table GT L N D)

def Correct (z : Output) : Prop :=
  Preserves start z.2 ∧ Grows start z.2 2 ∧
  match z.1 with
  | none => z.2 = start
  | some v => (C.setting e).accepts v.1 v.1.2 = true ∧
      (∀ i, (C.setting e).hashOf i v.1 = v.2 i ∧ z.2 (v.2 i) = some (v.1.2 i)) ∧
      (∀ i, C.InScope nonce digest (v.2 i)) ∧
      ∀ j, j ≠ v.2 0 → j ≠ v.2 1 → z.2 j = start j

omit [DecidableEq (Address GT L N D)] in
theorem Correct.outside {z : Output} (correct : C.Correct e nonce digest start z)
    (x : Addr) (other : ¬ C.InScope nonce digest x) : z.2 x = start x := by
  have h := correct.2.2
  cases ho : z.1 with
  | none =>
    rw [ho] at h
    exact congrFun h x
  | some v =>
    rw [ho] at h
    exact h.2.2.2 _ (fun eq => other (eq.symm ▸ h.2.2.1 0))
      (fun eq => other (eq.symm ▸ h.2.2.1 1))

theorem after_ok (ok : C.Valid w e) {z : Output}
    (h : z ∈ support (C.after e cyclic w nonce digest start)) :
    z.1 ≠ none ∧ C.Correct e nonce digest start z := by
  rw [after,support_map] at h
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨pass,read,kept,other⟩ := C.table_support e cyclic w nonce digest ok start ha
  refine ⟨by simp [release],kept,grows_two _ _ _ _ other,pass,read,?_,other⟩
  simp only [twoRead,readPacket,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at ha
  obtain ⟨t,_,⟨a,u⟩,_,⟨b,v⟩,_,rfl⟩ := ha
  exact C.query_inScope e cyclic w nonce digest t

theorem sim_ok (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid w e) {z : Output}
    (h : z ∈ support (C.simulateAfter e cyclic base start (C.visible w nonce digest))) :
    C.Correct e nonce digest start z := by
  have H := C.prior_stopped e cyclic w nonce digest base start gen ok
  have hh : Pr{let x ← C.simulateAfter e cyclic base start (C.visible w nonce digest)}[
        C.Correct e nonce digest start x] = 1 := by
    rw [← H.prEvent_eq,prEvent_eq_one_iff]
    intro x hx
    rw [support_map] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    unfold redact
    split
    · exact ⟨fun _ _ h => h,fun _ h => h.mono (Nat.le_add_right _ _),rfl⟩
    · exact (C.after_ok e cyclic w nonce digest start ok ha).2
  exact (prEvent_eq_one_iff _ _).mp hh z h

theorem stop_prob (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid w e) :
    Pr{let z ← C.simulateAfter e cyclic base start (C.visible w nonce digest)}[z.1 = none] =
      Pr{let t ← C.tapes}[Touched start (Q t e cyclic)] := by
  have H := C.prior_stopped e cyclic w nonce digest base start gen ok
  rw [← H.prEvent_eq,prEvent_map,← C.after_hit e cyclic w nonce digest start]
  apply prEvent_congr
  intro z
  unfold redact
  split
  · rename_i h; exact iff_of_true rfl h
  · rename_i h
    have HN : z.1 ≠ none := by
      intro eq
      apply h
      rw [clash,eq]
      trivial
    exact iff_of_false HN h

theorem exact_prior (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid w e) :
    letI : MeasurableSpace Output := ⊤
    measureETVDist (C.after e cyclic w nonce digest start)
      (C.simulateAfter e cyclic base start (C.visible w nonce digest)) =
        Pr{let t ← C.tapes}[Touched start (Q t e cyclic)] := by
  let : MeasurableSpace Output := ⊤
  refine le_antisymm (redact_tv start ?_ (C.after_hit e cyclic w nonce digest start).le) ?_
  · rw [C.sim_redacted]
    exact C.prior_stopped e cyclic w nonce digest base start gen ok
  · have H := measure_absDiff_apply_le_measureETVDist
      (C.after e cyclic w nonce digest start)
      (C.simulateAfter e cyclic base start (C.visible w nonce digest)) (s := {z | z.1 = none})
      MeasurableSet.of_discrete
    have real : Pr{let z ← C.after e cyclic w nonce digest start}[z.1 = none] = 0 :=
      (prEvent_eq_zero_iff _ _).mpr (fun _ hz => (C.after_ok e cyclic w nonce digest start ok hz).1)
    rw [← prEvent_eq_evalDist_of_discrete _ (fun z : Output => z.1 = none),
      ← prEvent_eq_evalDist_of_discrete _ (fun z : Output => z.1 = none),
      real,C.stop_prob e cyclic w nonce digest base start gen ok] at H
    simpa using H

end DeviceBinding.PSDate.Config
