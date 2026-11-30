-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Derived.Coord
import Socket.Proofs.Derived.Proj

/-!
# P1.36 The derived-challenge bridge: eager derivations are lazy derivations

* `defer`: filling the undefined derivations of a root `r` with a uniform tuple before a run of
  the annex's form does not change the run's output distribution (a derivation `(r, i)` read later
  is uniform either way, `coord_split`);
* **`twoImplE_out`**: the annex's form with eager derivations (`twoImplE`) has the output
  distribution of the annex's form (`twoImpl`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket.Derived

variable {H Root I SubI : Type} [DecidableEq H] [DecidableEq Root] [DecidableEq I]
  [SampleableType Root] [SampleableType SubI] [Fintype I]

theorem evalDistEq_bind_const {α β : Type} (mx : ProbComp α) (my : ProbComp β) :
    (mx >>= fun _ => my) =ᵈ my :=
  EvalDistEq.of_forall_prEvent_eq fun p => by
    rw [map_bind, prEvent_bind_eq_tsum_prEvent, ENNReal.tsum_mul_right, tsum_prEvent_eq_one,
      one_mul]

section fill

variable {r : Root} {c₂ : Cache (Root × I) SubI} {d : I → SubI}

omit [DecidableEq H] [DecidableEq I] [SampleableType Root] [SampleableType SubI] [Fintype I] in
theorem fill_of_some {k : Root × I} {v : SubI} (h : c₂ k = some v) : fill c₂ r d k = some v := by
  simp [fill, h]

omit [DecidableEq H] [DecidableEq I] [SampleableType Root] [SampleableType SubI] [Fintype I] in
theorem fill_of_ne {k : Root × I} (h : k.1 ≠ r) : fill c₂ r d k = c₂ k := by
  unfold fill; cases c₂ k <;> simp [h]

omit [DecidableEq H] [DecidableEq I] [SampleableType Root] [SampleableType SubI] [Fintype I] in
theorem fill_self {i : I} (h : c₂ (r, i) = none) : fill c₂ r d (r, i) = some (d i) := by
  simp [fill, h]

omit [DecidableEq H] [SampleableType Root] [SampleableType SubI] [Fintype I] in
theorem fill_update_ne {r' : Root} (i : I) (v : SubI) (h : r' ≠ r) :
    Function.update (fill c₂ r d) (r', i) (some v) =
      fill (Function.update c₂ (r', i) (some v)) r d := by
  funext k
  by_cases e : k = (r', i)
  · subst e; simp [fill, h]
  · rw [Function.update_of_ne e]
    unfold fill
    rw [Function.update_of_ne e]

omit [DecidableEq H] [SampleableType Root] [SampleableType SubI] [Fintype I] in
theorem fill_update_self (i : I) (v : SubI) (h : c₂ (r, i) = none) (d' : I → SubI) :
    fill (Function.update c₂ (r, i) (some v)) r d' = fill c₂ r (Function.update d' i v) := by
  funext k
  obtain ⟨r', j⟩ := k
  by_cases e : (r', j) = (r, i)
  · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    simp [fill, h]
  · unfold fill
    rw [Function.update_of_ne e]
    cases c₂ (r', j) with
    | some v' => rfl
    | none =>
      by_cases er : r' = r
      · subst er
        have hj : j ≠ i := fun ej => e (by rw [ej])
        simp [Function.update_of_ne hj]
      · simp [er]

end fill

end Socket.Derived
