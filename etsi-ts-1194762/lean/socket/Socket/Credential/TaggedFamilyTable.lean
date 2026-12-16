-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TaggedCoverage
import Socket.Credential.WordReader

/-! # One ordered row in a logical table

The real reader consults the cache in order, even on repeated addresses.
Only a row of distinct empty cells admits replacement by fresh draws.
-/

namespace Socket.Credential.TaggedFamily
open OracleComp OracleSpec ENNReal

variable {n : ℕ} {H R : Type} [DecidableEq H]

def write : {n : ℕ} → Cache H R → (Fin n → H) → (Fin n → R) → Cache H R
  | 0, σ, _, _ => σ
  | _+1, σ, keys, row =>
      write (Function.update σ (keys 0) (some (row 0))) (fun i => keys i.succ)
        (fun i => row i.succ)

variable [SampleableType R]

def reads (σ : Cache H R) (keys : Fin n → H) : ProbComp ((Fin n → R) × Cache H R) :=
  (simulateQ roImpl (WordReader.collect keys)).run σ

theorem reads_succ (σ : Cache H R) (keys : Fin (n+1) → H) :
    reads σ keys = (do
      let x ← (roStep (keys 0)).run σ
      let z ← reads x.2 (fun i => keys i.succ)
      pure (Fin.cons x.1 z.1,z.2)) := by
  simp only [reads,WordReader.collect,Star.seqFin,WordReader.ask,simulateQ_bind,
    simulateQ_spec_query,roImpl,StateT.run_bind,simulateQ_pure,StateT.run_pure]

theorem reads_fresh (σ : Cache H R) (keys : Fin n → H) (sep : Function.Injective keys)
    (miss : ∀ i, σ (keys i) = none) :
    reads σ keys =
      (fun row => (row,write σ keys row)) <$>
        Independent.packages (Y := fun _ : Fin n => R) (fun _ => $ᵗ R) := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih =>
    rw [reads_succ,roStep_run_fresh _ _ (miss 0),bind_map_left,Independent.packages,map_bind]
    refine bind_congr fun x => ?_
    have sep' : Function.Injective (fun i : Fin n => keys i.succ) :=
      fun _ _ h => Fin.succ_inj.mp (sep h)
    have miss' (i : Fin n) : Function.update σ (keys 0) (some x) (keys i.succ) = none :=
      (Function.update_of_ne (sep.ne (Fin.succ_ne_zero i)) _ _).trans (miss i.succ)
    rw [ih _ _ sep' miss',bind_map_left,Functor.map_map]
    simp only [map_eq_bind_pure_comp,Function.comp_def,write,Fin.cons_zero,Fin.cons_succ]

theorem untouched (σ : Cache H R) (keys : Fin n → H) {z} (hz : z ∈ support (reads σ keys))
    (h : H) (unused : ∀ i, h ≠ keys i) : z.2 h = σ h := by
  induction n generalizing σ with
  | zero =>
    simp only [reads,WordReader.collect,Star.seqFin,simulateQ_pure,StateT.run_pure,
      support_pure,Set.mem_singleton_iff] at hz
    subst z
    rfl
  | succ n ih =>
    rw [reads_succ,mem_support_bind_iff] at hz
    obtain ⟨step,hs,hz⟩ := hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨rest,hr,hz⟩ := hz
    rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    refine (ih step.2 (fun i => keys i.succ) hr (fun i => unused i.succ)).trans ?_
    cases k : σ (keys 0) with
    | none =>
      rw [roStep_run_fresh _ _ k,support_map] at hs
      obtain ⟨_,_,rfl⟩ := hs
      exact Function.update_of_ne (unused 0) _ _
    | some a =>
      rw [Socket.Derived.roStep_run_cached _ _ k,support_pure,Set.mem_singleton_iff] at hs
      subst step
      rfl

/-- All earlier cells survive, all returned words are present, nothing
else changed, and verification reads the very same row without a draw. -/
theorem stored (σ : Cache H R) (keys : Fin n → H) {z} (hz : z ∈ support (reads σ keys)) :
    (∀ i, z.2 (keys i) = some (z.1 i)) ∧
    (∀ h r, σ h = some r → z.2 h = some r) ∧
    (∀ h, (∀ i, h ≠ keys i) → z.2 h = σ h) ∧
    reads z.2 keys = pure z := by
  obtain ⟨row,prior⟩ := WordReader.collect_run_support keys σ hz
  exact ⟨row,prior,untouched σ keys hz,WordReader.collect_run_cached keys z.2 z.1 row⟩

end Socket.Credential.TaggedFamily
