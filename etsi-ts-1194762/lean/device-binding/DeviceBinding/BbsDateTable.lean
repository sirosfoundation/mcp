-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.BbsDateAttempt
import Socket.Proofs.Derived.Proj

/-! # Exact table support for an honest BBS and DATE attempt

Old entries survive. All and only the two actual addresses may change,
even if the BBS response triggers the visible rejection. -/

namespace DeviceBinding.BbsDate.Config
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Prepared
variable {N L U : ℕ} {Msg GT : Type} {C : Config L N Msg} (w : C.Prepared U)
  [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "S" => setting (C.ports pair) C.check

theorem readCell (σ : Cache Addresses FieldWord) (x : Addresses)
    {z : FieldWord × Cache Addresses FieldWord}
    (h : z ∈ support ((roStep x).run σ)) :
    z.2 x = some z.1 ∧ (∀ j v, σ j = some v → z.2 j = some v) ∧
    ∀ j, j ≠ x → z.2 j = σ j := by
  cases h₀ : σ x with
  | none =>
    rw [roStep_run_fresh _ _ h₀,support_map] at h
    obtain ⟨a,_,rfl⟩ := h
    refine ⟨Function.update_self _ _ _,?_,fun _ hn => Function.update_of_ne hn _ _⟩
    intro j b hb
    have ne : j ≠ x := fun e => by rw [e,h₀] at hb; cases hb
    exact (Function.update_of_ne ne _ _).trans hb
  | some a =>
    rw [Derived.roStep_run_cached _ _ h₀,support_pure,Set.mem_singleton_iff] at h
    subst z
    exact ⟨h₀,fun _ _ h => h,fun _ _ => rfl⟩

theorem emit_ok (a b : FieldWord) {o : Decorated (Packet L N Msg)}
    (ok : w.emit a b = some o) :
    (S).accepts o o.2 = true ∧ o.2 = answers a b ∧
    ∀ i, (S).hashOf i o = w.queries i := by
  unfold emit at ok
  split at ok
  next v =>
    cases Option.some.inj ok
    exact ⟨w.passes pair _ v,rfl,w.readback pair _ v⟩
  next => contradiction

theorem attempt_support (σ : Cache Addresses FieldWord)
    {z : Option (Decorated (Packet L N Msg)) × Cache Addresses FieldWord}
    (h : z ∈ support (w.attempt.run σ)) :
    (∀ j v, σ j = some v → z.2 j = some v) ∧
    ∃ (m : Masks BLSScalar U N) (a b : FieldWord),
      let v := w.remask m
      z.1 = v.emit a b ∧
      (∀ j, j ≠ v.queries 0 → j ≠ v.queries 1 → z.2 j = σ j) ∧
      (∀ i, z.2 (v.queries i) = some (answers a b i)) ∧
      ∀ o, z.1 = some o → (S).accepts o o.2 = true ∧
        ∀ i, (S).hashOf i o = v.queries i ∧ z.2 ((S).hashOf i o) = some (o.2 i) := by
  simp only [attempt,StateT.run_bind,StateT.run_lift,bind_assoc,pure_bind,StateT.run_pure,
    mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨m,_,⟨a,u⟩,ha,⟨b,v⟩,hb,rfl⟩ := h
  obtain ⟨ac,hac,hau⟩ := readCell _ _ ha
  obtain ⟨bc,hbc,hbu⟩ := readCell _ _ hb
  have cells : ∀ i, v ((w.remask m).queries i) = some (answers a b i) := by
    intro i
    fin_cases i
    · exact hbc _ _ ac
    · exact bc
  refine ⟨fun j x hx => hbc j x (hac j x hx),m,a,b,rfl,
    fun j hn hm => (hbu j hm).trans (hau j hn),cells,?_⟩
  intro o ok
  obtain ⟨acc,eq,addr⟩ := (w.remask m).emit_ok pair a b ok
  refine ⟨acc,fun i => ⟨addr i,?_⟩⟩
  rw [addr i,eq]
  exact cells i

end Prepared
end DeviceBinding.BbsDate.Config
