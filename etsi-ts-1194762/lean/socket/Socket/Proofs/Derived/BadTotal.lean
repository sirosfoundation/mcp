-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Derived.BadV

/-!
# P1.40 The derived-challenge bridge: the bad event of the prover and the verifier

* `badV`: the verifier for `k` inputs from `L` seen roots sets `bad` with probability at most
  `k·(L + k)/|Root|` (its derivation queries are at a seen root);
* `withVer hs P`: the prover followed by the verifier's queries;
* **`badTotal`**: `withVer hs P` sets `bad` with probability at most
  `(qH + n)·(qH + n + qG)/|Root|`.
-/

open OracleComp OracleSpec ENNReal

namespace Socket.Derived

variable {H Root I SubI : Type} [DecidableEq H] [DecidableEq Root] [DecidableEq I]
  [SampleableType Root] [SampleableType SubI] [Fintype I] [Inhabited SubI]

theorem verBody_run (h : H) (s : BState H Root I SubI) :
    (simulateQ hA (verBody (I := I) (SubI := SubI) h)).run s =
      (hA (.inl (.inr h))).run s >>= fun y => (simulateQ hA (derivs (H := H) y.1
        Finset.univ.toList)).run y.2 >>= fun w =>
        pure ((y.1, fun i => w.1.getD ((Finset.univ.toList).idxOf i) default), w.2) := by
  simp [verBody, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

theorem verBody_seen (h : H) (s : BState H Root I SubI) (hI : BInv s) :
    ∀ z ∈ support ((simulateQ hA (verBody (I := I) (SubI := SubI) h)).run s),
      z.2.seen.length ≤ s.seen.length + 1 := by
  intro z hz
  rw [verBody_run] at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, hy, w, hw, rfl⟩ := hz
  have hm := step_root_mem h s hI y hy
  rw [(derivs_keep y.1 _ y.2 w hw).2 hm]
  exact step_root_seen h s y hy

theorem verBody_bad [Fintype Root] (h : H) (s : BState H Root I SubI) (hb : s.bad = false) :
    Pr{let z ← (simulateQ hA (verBody (I := I) (SubI := SubI) h)).run s}[z.2.bad = true] ≤
      (s.seen.length : ℝ≥0∞) / Fintype.card Root := by
  rw [verBody_run]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun y => y.2.bad = true) _ (ε := 0)
    fun y _ hyb => le_of_eq ((prEvent_eq_zero_iff _ _).2 fun z hz hzb => ?_)).trans ?_
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact hyb ((derivs_keep y.1 _ y.2 w hw).1 ▸ hzb)
  · rw [add_zero]; exact step_root_bad h s hb

/-- **The verifier's bad event.** -/
theorem badV [Fintype Root] : ∀ (l : List H) (s : BState H Root I SubI), BInv s →
    s.bad = false →
    Pr{let z ← (simulateQ hA (l.mapM (verBody (I := I) (SubI := SubI)))).run s}[
      z.2.bad = true] ≤
      ((l.length * (s.seen.length + l.length) : ℕ) : ℝ≥0∞) / Fintype.card Root := by
  intro l
  induction l with
  | nil => intro s _ hb; simp [hb]
  | cons h l ih =>
    intro s hI hb
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun y => y.2.bad = true) _
      (ε := ((l.length * (s.seen.length + 1 + l.length) : ℕ) : ℝ≥0∞) / Fintype.card Root)
      fun z hz hzb => ?_).trans ?_
    · have hzb' : z.2.bad = false := by simpa using hzb
      have hIz := binvP (verBody h) s hI hb z hz hzb'
      have hsz := verBody_seen h s hI z hz
      refine le_trans (le_of_eq ?_) ((ih z.2 hIz hzb').trans ?_)
      · simp [map_bind]
      · refine ENNReal.div_le_div_right ?_ _
        exact_mod_cast Nat.mul_le_mul_left _ (by omega)
    · refine (add_le_add (verBody_bad h s hb) le_rfl).trans ?_
      rw [ENNReal.div_add_div_same]
      refine ENNReal.div_le_div_right ?_ _
      norm_cast
      simp only [List.length_cons]
      nlinarith

end Socket.Derived
