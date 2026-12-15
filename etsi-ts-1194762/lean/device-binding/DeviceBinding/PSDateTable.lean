-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePrivacy

/-! # The lazy oracle and the full PS plus DATE view

The actual program issues two tagged queries against a single cache.
A transcript plus these two cells suffices to reconstruct the entire
table from an empty start. Both replies and both addresses are visible.
The table is retained even when the caller provides a prior history. -/

namespace DeviceBinding.PSDate.Config

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT : Type} (C : Config L N D Msg)

abbrev Table (GT : Type) (L N D : ℕ) := Cache (Address GT L N D) FieldWord

local notation "Cache₂" => Table GT L N D
local notation "Transcript" => View GT L N D Msg

variable [DecidableEq (Address GT L N D)]

def store (start : Cache₂) (v : Transcript) : Cache₂ :=
  Function.update (Function.update start (v.2 0) (some (v.1.2 0)))
    (v.2 1) (some (v.1.2 1))

theorem fresh_step {A : Type} [DecidableEq A] (c : Cache A FieldWord) (x : A)
    (fresh : c x = none) :
    (roStep x).run c = (do
      let a ← $ᵗ FieldWord
      pure (a,Function.update c x (some a))) := by
  simp [roStep,fresh,StateT.run_bind,StateT.run_get,StateT.run_lift]

variable [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (w : Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)

local notation "Q" => C.queries w nonce digest
local notation "A" => C.answer w nonce digest

omit [DecidableEq (Address GT L N D)] in
theorem distinct_queries (t : C.Tape) : Q t e cyclic 1 ≠ Q t e cyclic 0 :=
  Sum.inr_ne_inl

def readPacket (start : Cache₂) (t : C.Tape) : ProbComp (Transcript × Cache₂) := do
  let addr := Q t e cyclic
  let (a,t₁) ← (roStep (addr 0)).run start
  let (b,t₂) ← (roStep (addr 1)).run t₁
  pure ((A t cyclic (words a b),addr),t₂)

theorem readPacket_fresh (start : Cache₂) (t : C.Tape)
    (h₀ : start (Q t e cyclic 0) = none) (h₁ : start (Q t e cyclic 1) = none) :
    C.readPacket e cyclic w nonce digest start t = (do
      let a ← $ᵗ FieldWord
      let b ← $ᵗ FieldWord
      let v := (A t cyclic (words a b),Q t e cyclic)
      pure (v,store start v)) := by
  simp only [readPacket]
  rw [fresh_step _ _ h₀]
  simp only [bind_assoc,pure_bind]
  congr 1
  funext a
  have H := C.distinct_queries e cyclic w nonce digest t
  rw [fresh_step _ _ ((Function.update_of_ne H _ _).trans h₁)]
  simp only [bind_assoc,pure_bind]
  rfl

noncomputable def twoRead (start : Cache₂) : ProbComp (Transcript × Cache₂) :=
  C.tapes >>= C.readPacket e cyclic w nonce digest start

theorem twoRead_empty :
    C.twoRead e cyclic w nonce digest (fun _ => none) =
      (fun z => (z,store (fun _ => none) z)) <$> C.play e cyclic w nonce digest := by
  simp only [twoRead,play,map_bind,map_pure]
  exact congrArg (fun f => C.tapes >>= f)
    (funext fun t => C.readPacket_fresh e cyclic w nonce digest (fun _ => none) t rfl rfl)

variable (base : BlsG1)

noncomputable def tableSim (p : Public L D Msg) : ProbComp (Transcript × Cache₂) :=
  (fun z => (z,store (fun _ => none) z)) <$> C.simulator p e cyclic base

theorem table_privacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid w e) :
    C.twoRead e cyclic w nonce digest (fun _ => none) =ᵈ
      C.tableSim e cyclic base (C.visible w nonce digest) := by
  rw [C.twoRead_empty]
  exact (C.privacy e cyclic base w nonce digest gen ok).map _

include base in
theorem table_twoCredentials (gen : Function.Surjective fun a : BLSScalar => a • base)
    (w' : Holder L Msg) (ok : C.Valid w e) (ok' : C.Valid w' e)
    (key : w.key = w'.key) (same : ∀ i, w.record (C.rev i) = w'.record (C.rev i)) :
    C.twoRead e cyclic w nonce digest (fun _ => none) =ᵈ
      C.twoRead e cyclic w' nonce digest (fun _ => none) := by
  rw [C.twoRead_empty,C.twoRead_empty]
  exact (C.twoCredentials e cyclic base w nonce digest gen w' ok ok' key same).map _


theorem step_data {R : Type} [DecidableEq R] (start : Cache R FieldWord) (x : R)
    {z : FieldWord × Cache R FieldWord} (h : z ∈ support ((roStep x).run start)) :
    z.2 x = some z.1 ∧ (∀ j a, start j = some a → z.2 j = some a) ∧
      ∀ j, j ≠ x → z.2 j = start j := by
  cases h₀ : start x with
  | none =>
    rw [fresh_step _ _ h₀,mem_support_bind_iff] at h
    obtain ⟨b,_,h⟩ := h
    rw [support_pure,Set.mem_singleton_iff] at h
    subst z
    refine ⟨Function.update_self _ _ _,?_,fun _ hn => Function.update_of_ne hn _ _⟩
    intro j a ha
    have ne : j ≠ x := fun eq => by rw [eq,h₀] at ha; cases ha
    exact (Function.update_of_ne ne _ _).trans ha
  | some a =>
    simp only [roStep,StateT.run_bind,StateT.run_get,pure_bind,h₀,StateT.run_pure,
      support_pure,Set.mem_singleton_iff] at h
    subst z
    exact ⟨h₀,fun _ _ h => h,fun _ _ => rfl⟩

/-- No freshness condition on the initial table. Honest verification
reads exactly the two replies in the returned table, old cells retain
their answers and no other cell is changed. -/
theorem table_support (ok : C.Valid w e) (start : Cache₂) {z : Transcript × Cache₂}
    (h : z ∈ support (C.twoRead e cyclic w nonce digest start)) :
    (C.setting e).accepts z.1.1 z.1.1.2 = true ∧
    (∀ i, (C.setting e).hashOf i z.1.1 = z.1.2 i ∧
      z.2 (z.1.2 i) = some (z.1.1.2 i)) ∧
    (∀ j a, start j = some a → z.2 j = some a) ∧
    (∀ j, j ≠ z.1.2 0 → j ≠ z.1.2 1 → z.2 j = start j) := by
  simp only [twoRead,readPacket,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨t,_,⟨a,u⟩,ha,⟨b,v⟩,hb,rfl⟩ := h
  obtain ⟨ac,hac,hau⟩ := step_data _ _ ha
  obtain ⟨bc,hbc,hbu⟩ := step_data _ _ hb
  refine ⟨C.passes w nonce digest t e cyclic ok (words a b),
    fun i => ⟨C.readback w nonce digest t e cyclic ok (words a b) i,?_⟩,
    fun j x hx => hbc j x (hac j x hx),
    fun j hn hm => (hbu j hm).trans (hau j hn)⟩
  fin_cases i
  · exact hbc _ _ ac
  · exact bc

end DeviceBinding.PSDate.Config
