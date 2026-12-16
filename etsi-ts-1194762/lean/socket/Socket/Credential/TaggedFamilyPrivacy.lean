-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TaggedFamilySchedule
import Socket.Credential.PublicParameters

/-! # From one-read local simulation to the entire finite presentation

Reorder only the independent tape and fresh answer draws after proving
the ordered lazy program has exactly that law on clear, separated tags.
-/

namespace Socket.Credential.TaggedFamily
open OracleComp OracleSpec ENNReal Tagged Independent MeasureTheory

variable {n : ℕ} {H R O : Type} {T A : Fin n → Type}

theorem map_each (f : ∀ i, T i → A i) (a : ∀ i, ProbComp (T i)) :
    (fun r : ∀ i, T i => fun i => f i (r i)) <$> packages a =
      packages (fun i => f i <$> a i) := by
  induction n with
  | zero =>
    simp only [packages,map_pure]
    exact congrArg pure (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [packages,packages,bind_map_left,map_bind]
    refine bind_congr fun _ => ?_
    rw [← ih (T := fun i => T i.succ) (A := fun i => A i.succ)
      (fun i => f i.succ) (fun i => a i.succ)]
    simp only [Functor.map_map]
    congr 1
    funext t i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]
    | succ i => simp only [Fin.cons_succ]

variable [SampleableType R] (roles : ∀ i, Role (T i) (A i) H R)

theorem fresh_law :
    (do
      let t ← packages (fun i => (roles i).tape)
      let w ← packages (Y := fun _ : Fin n => R) (fun _ => $ᵗ R)
      pure (answer roles t w)) =ᵈ packages (fun i => (roles i).fresh) := by
  let f (i : Fin n) (p : T i × R) := (roles i).answer p.1 p.2
  have law := (params_first (Y := fun _ => R) (fun i => (roles i).tape)
    (fun _ _ => $ᵗ R)).symm.map (fun v => fun i => f i (v i))
  rw [together,map_each,separate,map_bind] at law
  simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def,zip,f] at law
  exact law

variable [DecidableEq H] (σ : Cache H R) (pack : (∀ i, A i) → Option O)

theorem factor (read : ∀ i, (roles i).Readback) (sep : Apart roles)
    (clear : ∀ i, (roles i).Clear σ) :
    play σ pack roles =ᵈ
      simulate σ pack (fun i => (roles i).cell) (fun i => (roles i).fresh) := by
  refine (EvalDistEq.bind_right _ (on_tapes σ pack roles read sep clear)).trans ?_
  have h := (fresh_law roles).map (assemble σ pack (fun i => (roles i).cell))
  simp only [map_bind,map_pure] at h
  exact h

theorem local_bound (read : ∀ i, (roles i).Readback) (sep : Apart roles)
    (clear : ∀ i, (roles i).Clear σ) (models : ∀ i, ProbComp (A i)) (ε : Fin n → ℝ≥0∞)
    (each : ∀ i, Session.tv (roles i).fresh (models i) ≤ ε i) :
    Session.tv (play σ pack roles)
      (simulate σ pack (fun i => (roles i).cell) models) ≤ ∑ i, ε i := by
  let : MeasurableSpace (Result H R O) := ⊤
  rw [Session.tv,measureETVDist_congr (factor roles σ pack read sep clear) EvalDistEq.rfl]
  exact (distance_map _ _ _).trans (packages_distance _ _ ε each)

theorem local_simulation (read : ∀ i, (roles i).Readback) (sep : Apart roles)
    (clear : ∀ i, (roles i).Clear σ) (models : ∀ i, ProbComp (A i))
    (each : ∀ i, (roles i).fresh =ᵈ models i) :
    play σ pack roles =ᵈ simulate σ pack (fun i => (roles i).cell) models := by
  apply Session.eq_of_zero
  have cmp := local_bound roles σ pack read sep clear models (fun _ => 0)
    (fun i => exact_local (each i))
  simpa using cmp

end Socket.Credential.TaggedFamily
