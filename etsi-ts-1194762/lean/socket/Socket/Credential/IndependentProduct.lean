-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.Stat

/-! # Independent packages with different output types

The product is conditional on the fixed public setup and the shared
commitments. A package can contain both a local setup and its proof.
No composition rule for correlated oracle programming is assumed. -/

namespace Socket.Credential.Independent

open OracleComp OracleSpec ENNReal MeasureTheory

noncomputable def distance {A : Type} (p q : ProbComp A) : ℝ≥0∞ :=
  let : MeasurableSpace A := ⊤
  measureETVDist p q

theorem distance_self {A : Type} (p : ProbComp A) : distance p p = 0 := by
  let : MeasurableSpace A := ⊤
  exact measureETVDist_self p

theorem distance_map {A B : Type} (h : A → B) (p q : ProbComp A) :
    distance (h <$> p) (h <$> q) ≤ distance p q := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  exact measureETVDist_map_le _ _ _ Measurable.of_discrete

theorem distance_bind {A B : Type} (p q : ProbComp A) (f g : A → ProbComp B)
    {a b : ℝ≥0∞} (first : distance p q ≤ a)
    (next : ∀ x, distance (f x) (g x) ≤ b) :
    distance (p >>= f) (q >>= g) ≤ a + b := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  apply (measureETVDist_triangle _ (q >>= f) _).trans
  refine add_le_add ((measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans first) ?_
  have h := measureETVDist_bind_bind_le_lintegral q f g Measurable.of_discrete Measurable.of_discrete
    (fun _ => b) (ae_evalDist_of_forall_mem_support q (fun x _ => next x))
  simpa using h

/-- Distinct local randomness in a heterogeneous family. -/
def packages : {n : ℕ} → {Y : Fin n → Type} →
    ((i : Fin n) → ProbComp (Y i)) → ProbComp ((i : Fin n) → Y i)
  | 0, _, _ => pure fun i => Fin.elim0 i
  | n+1, Y, k => do
    let a ← k 0
    Fin.cons (α := Y) a <$> packages (Y := fun i : Fin n => Y i.succ) (fun i => k i.succ)

variable {n : ℕ} {Y : Fin n → Type}

theorem packages_distance (p q : (i : Fin n) → ProbComp (Y i)) (ε : Fin n → ℝ≥0∞)
    (each : ∀ i, distance (p i) (q i) ≤ ε i) :
    distance (packages p) (packages q) ≤ ∑ i, ε i := by
  induction n with
  | zero => rw [packages,packages,distance_self]; exact zero_le
  | succ n ih =>
    rw [packages,packages,Fin.sum_univ_succ]
    have tail := ih (Y := fun i => Y i.succ) (fun i => p i.succ) (fun i => q i.succ)
      (fun i => ε i.succ) (fun i => each i.succ)
    exact distance_bind _ _ _ _ (each 0) fun a =>
      (distance_map (Fin.cons (α := Y) a) _ _).trans tail

/-- Every realized component comes from its own local computation. -/
theorem packages_support (p : (i : Fin n) → ProbComp (Y i))
    {v} (h : v ∈ support (packages p)) : ∀ i, v i ∈ support (p i) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [packages,mem_support_bind_iff] at h
    obtain ⟨a,ha,rest⟩ := h
    rw [support_map] at rest
    obtain ⟨w,hw,rfl⟩ := rest
    intro i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact ha
    | succ i =>
      rw [Fin.cons_succ]
      exact ih (Y := fun i => Y i.succ) (fun j => p j.succ) hw i

end Socket.Credential.Independent
