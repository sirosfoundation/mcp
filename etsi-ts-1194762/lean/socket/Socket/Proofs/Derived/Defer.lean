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
theorem fill_update_ne (r' : Root) (i : I) (v : SubI) :
    Function.update (fill c₂ r d) (r', i) (some v) =
      fill (Function.update c₂ (r', i) (some v)) r d := by
  funext k
  by_cases e : k = (r', i)
  · subst e; simp [fill]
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

omit [Fintype I] in
theorem twoImpl_run_coin (n : ℕ) (st : Cache H Root × Cache (Root × I) SubI) :
    (twoImpl (H := H) (Root := Root) (I := I) (SubI := SubI) (.inl (.inl n))).run st =
      liftM (unifSpec.query n) >>= fun a => pure (a, st) := rfl

omit [Fintype I] in
theorem twoImpl_run_root (h : H) (st : Cache H Root × Cache (Root × I) SubI) :
    (twoImpl (.inl (.inr h))).run st =
      (roStep h).run st.1 >>= fun z => pure (z.1, (z.2, st.2)) := rfl

omit [Fintype I] in
theorem twoImpl_run_deriv (q : Root × I) (st : Cache H Root × Cache (Root × I) SubI) :
    (twoImpl (H := H) (.inr q)).run st =
      (roStep q).run st.2 >>= fun z => pure (z.1, (st.1, z.2)) := rfl

/-- **Deferred derivations.** -/
theorem defer (r : Root) {α : Type} : ∀ (oa : OracleComp (TwoSpec H Root I SubI) α)
    (st : Cache H Root × Cache (Root × I) SubI),
    (Prod.fst <$> (($ᵗ (I → SubI)) >>= fun d => (simulateQ twoImpl oa).run (st.1, fill st.2 r d)))
      =ᵈ (Prod.fst <$> (simulateQ twoImpl oa).run st) := by
  classical
  have : Fintype SubI := Fintype.ofFinite SubI
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st
    simp only [simulateQ_pure, StateT.run_pure, map_bind, map_pure]
    exact evalDistEq_bind_const _ _
  | query_bind t f ih =>
    intro st
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with (n | h) | ⟨r', i⟩
    · simp only [twoImpl_run_coin, bind_assoc, pure_bind]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind EvalDistEq.rfl fun a => by
        simpa only [map_bind] using ih a st
    · simp only [twoImpl_run_root, bind_assoc, pure_bind]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind EvalDistEq.rfl fun z => by
        simpa only [map_bind] using ih z.1 (z.2, st.2)
    · simp only [twoImpl_run_deriv, bind_assoc, pure_bind]
      cases hc : st.2 (r', i) with
      | some v =>
        simp only [roStep_run_cached _ _ hc, roStep_run_cached _ _ (fill_of_some hc), pure_bind]
        simpa only [map_bind] using ih v (st.1, st.2)
      | none =>
        by_cases er : r' = r
        · subst er
          simp only [roStep_run_cached _ _ (fill_self (d := _) hc), pure_bind,
            roStep_run_fresh _ _ hc, bind_map_left]
          have key : ∀ v, (Prod.fst <$> (simulateQ twoImpl (f v)).run
              (st.1, Function.update st.2 (r', i) (some v))) =ᵈ
              (($ᵗ (I → SubI)) >>= fun d' => Prod.fst <$> (simulateQ twoImpl (f v)).run
                (st.1, fill st.2 r' (Function.update d' i v))) := by
            intro v
            have h := (ih v (st.1, Function.update st.2 (r', i) (some v))).symm
            simp only [map_bind, fill_update_self i v hc] at h
            exact h
          refine EvalDistEq.trans ?_ (EvalDistEq.bind EvalDistEq.rfl fun v => (key v).symm)
          have h := EvalDistEq.bind (coord_split (SubI := SubI) i)
            (f := fun p => Prod.fst <$> (simulateQ twoImpl (f p.2)).run (st.1, fill st.2 r' p.1))
            (g := fun p => Prod.fst <$> (simulateQ twoImpl (f p.2)).run (st.1, fill st.2 r' p.1))
            fun _ => EvalDistEq.rfl
          simp only [bind_assoc, pure_bind] at h
          exact h.symm
        · have hc' : ∀ d, fill st.2 r d (r', i) = none := fun d => by rw [fill_of_ne er, hc]
          simp only [roStep_run_fresh _ _ (hc' _), roStep_run_fresh _ _ hc, bind_map_left,
            fill_update_ne]
          refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
          exact EvalDistEq.bind EvalDistEq.rfl fun v => by
            simpa only [map_bind] using ih v (st.1, Function.update st.2 (r', i) (some v))

/-- **Eager derivations have the output distribution of lazy ones.** -/
theorem twoImplE_out {α : Type} : ∀ (oa : OracleComp (TwoSpec H Root I SubI) α)
    (st : Cache H Root × Cache (Root × I) SubI),
    (Prod.fst <$> (simulateQ twoImplE oa).run st) =ᵈ
      (Prod.fst <$> (simulateQ twoImpl oa).run st) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro st; rfl
  | query_bind t f ih =>
    intro st
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with (n | h) | q
    · exact EvalDistEq.bind EvalDistEq.rfl fun z => ih z.1 z.2
    · cases hc : st.1 h with
      | some r =>
        simp only [twoImplE, StateT.run_mk, hc, pure_bind, twoImpl_run_root,
          roStep_run_cached _ _ hc]
        exact ih r st
      | none =>
        simp only [twoImplE, StateT.run_mk, hc, bind_assoc, pure_bind, twoImpl_run_root,
          roStep_run_fresh _ _ hc, bind_map_left]
        refine EvalDistEq.bind EvalDistEq.rfl fun r => ?_
        refine (EvalDistEq.bind EvalDistEq.rfl fun d => ih r _).trans ?_
        have := defer r (f r) (Function.update st.1 h (some r), st.2)
        simpa only [map_bind] using this
    · simp only [twoImplE, StateT.run_mk, twoImpl_run_deriv]
      exact EvalDistEq.bind EvalDistEq.rfl fun z => ih z.1 z.2

end Socket.Derived
