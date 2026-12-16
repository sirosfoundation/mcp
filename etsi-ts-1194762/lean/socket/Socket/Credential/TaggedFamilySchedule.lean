-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TaggedFamilyTable

/-! # A single public preflight, then all reads, then packing

Each role has its own tape and local response type. A suppressed
response can be represented in that type and handled by pack.
-/

namespace Socket.Credential.TaggedFamily
open OracleComp OracleSpec ENNReal Tagged

variable {n : ℕ} {H R O B : Type} {T A : Fin n → Type}

def gather (u : Fin n → Option B) : Option (Fin n → B) :=
  if h : ∀ i, (u i).isSome then some (fun i => (u i).get (h i)) else none

theorem gather_all (u : Fin n → Option B) (v : Fin n → B) :
    gather u = some v ↔ ∀ i, u i = some (v i) := by
  constructor
  · intro h
    unfold gather at h
    split at h
    · cases h
      intro i
      exact (Option.some_get _).symm
    · contradiction
  · intro h
    rw [show u = (fun i => some (v i)) from funext h]
    simp [gather]

theorem gather_missing (u : Fin n → Option B) (i : Fin n) (missing : u i = none) :
    gather u = none := by
  unfold gather
  have bad : ¬ ∀ j, (u j).isSome := fun all => by simpa [missing] using all i
  rw [dite_eq_right bad]

def keys (roles : ∀ i, Role (T i) (A i) H R) (t : ∀ i, T i) :=
  gather fun i => (roles i).ask (t i)

def answer (roles : ∀ i, Role (T i) (A i) H R) (t : ∀ i, T i) (w : Fin n → R) :
    ∀ i, A i := fun i => (roles i).answer (t i) (w i)

def Apart (roles : ∀ i, Role (T i) (A i) H R) : Prop :=
  ∀ i j, i ≠ j → (roles i).Apart (roles j)

theorem distinct (roles : ∀ i, Role (T i) (A i) H R) (sep : Apart roles)
    (t : ∀ i, T i) {a} (ok : keys roles t = some a) : Function.Injective a := by
  have ask := (gather_all _ _).mp ok
  intro i j eq
  by_contra ne
  exact sep i j ne _ _ _ _ (ask i) (ask j) eq.symm

variable [DecidableEq H] (σ : Cache H R) (pack : (∀ i, A i) → Option O)

def assemble (cell : ∀ i, A i → Option (H × R)) (v : ∀ i, A i) : Result H R O :=
  match gather (fun i => cell i (v i)) with
  | none => (none, σ)
  | some row =>
    if ∀ i, (σ (row i).1).isNone then
      (pack v,write σ (fun i => (row i).1) (fun i => (row i).2))
    else (none,σ)

def simulate (cell : ∀ i, A i → Option (H × R)) (models : ∀ i, ProbComp (A i)) :
    ProbComp (Result H R O) :=
  assemble σ pack cell <$> Independent.packages models

variable [SampleableType R] (roles : ∀ i, Role (T i) (A i) H R)

def attempt (t : ∀ i, T i) : ProbComp (Result H R O) :=
  match keys roles t with
  | none => pure (none,σ)
  | some a => do
    let z ← reads σ a
    pure (pack (answer roles t z.1),z.2)

def play : ProbComp (Result H R O) := do
  let t ← Independent.packages (fun i => (roles i).tape)
  attempt σ pack roles t

theorem cancel (t : ∀ i, T i) (i : Fin n) (missing : (roles i).ask (t i) = none) :
    attempt σ pack roles t = pure (none,σ) := by
  rw [attempt,keys,gather_missing _ i missing]

/-- Every required cell is reconstructed on a post-read rejection too.
No table-clearance or separation assumption is needed. -/
theorem attempt_support (t : ∀ i, T i) {a} (ok : keys roles t = some a)
    {z} (hz : z ∈ support (attempt σ pack roles t)) :
    ∃ row : Fin n → R, z.1 = pack (answer roles t row) ∧
      (∀ i, z.2 (a i) = some (row i)) ∧
      (∀ h r, σ h = some r → z.2 h = some r) ∧
      (∀ h, (∀ i, h ≠ a i) → z.2 h = σ h) ∧
      reads z.2 a = pure (row,z.2) := by
  simp only [attempt,ok,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨step,hs,rfl⟩ := hz
  exact ⟨step.1,rfl,stored σ a hs⟩

theorem on_tapes (read : ∀ i, (roles i).Readback) (sep : Apart roles)
    (clear : ∀ i, (roles i).Clear σ) (t : ∀ i, T i) :
    attempt σ pack roles t =ᵈ (do
      let w ← Independent.packages (Y := fun _ : Fin n => R) (fun _ => $ᵗ R)
      pure (assemble σ pack (fun i => (roles i).cell) (answer roles t w))) := by
  cases h : keys roles t with
  | none =>
    have missing : ∃ i, (roles i).ask (t i) = none := by
      by_contra! all
      have ready : ∀ i, ((roles i).ask (t i)).isSome :=
        fun i => Option.isSome_iff_ne_none.mpr (all i)
      rw [keys,gather,dite_eq_left ready] at h
      contradiction
    obtain ⟨i,hi⟩ := missing
    have hc (w : Fin n → R) : (roles i).cell (answer roles t w i) = none := by
      rw [answer,read i,hi,Option.map_none]
    have stop (w : Fin n → R) :
        assemble σ pack (fun j => (roles j).cell) (answer roles t w) = (none,σ) := by
      rw [assemble,gather_missing _ i (hc w)]
    simp only [cancel σ pack roles t i hi,stop]
    exact (EvalDistEq.bind_const _ _).symm
  | some a =>
    have ask := (gather_all _ _).mp h
    have miss (i : Fin n) := clear i _ _ (ask i)
    simp only [attempt,h,reads_fresh σ a (distinct roles sep t h) miss,bind_map_left]
    refine EvalDistEq.bind_right _ fun w => ?_
    have cell : gather (fun i => (roles i).cell (answer roles t w i)) =
        some (fun i => (a i,w i)) := by
      refine (gather_all _ _).mpr fun i => ?_
      rw [answer,read i,ask i,Option.map_some]
    simp only [assemble,cell,miss,Option.isNone_none]
    rw [ite_eq_left (fun _ => trivial)]

end Socket.Credential.TaggedFamily
