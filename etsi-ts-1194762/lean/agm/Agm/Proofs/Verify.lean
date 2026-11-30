-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.Simulate

/-!
# P2.4 The verifier's queries

The verifier's loop `seqFin fun i => verifyAt A (hs i)` (`sp = unifSpec`):
- `verifyAt_spec`: a query reads a cached challenge, or records a fresh one without explanation;
- `loop_spec`: the loop keeps the basis and every entry, adds only entries without explanation,
  and returns the challenge cached at each of its inputs;
- `loop_bad`: the loop's fresh challenge at a first occurrence of an uncached input equals a
  given target with probability at most `n/N`.
-/

namespace Agm

open OracleComp OracleSpec Star
open scoped ENNReal

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type}
variable [DecidableEq H] [DecidableEq G]

/-- One verifier query: a cache hit, or a fresh challenge recorded without explanation. -/
theorem verifyAt_spec (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type} (h : H)
    (st : GState F G H σ) (c : F) (st1 : GState F G H σ)
    (hm : (c, st1) ∈ support ((verifyAt (sp := unifSpec) A h).run st)) :
    (∃ e, st.cache (h, A.groupsOf h) = some e ∧ c = e.chal ∧ st1 = st) ∨
      (st.cache (h, A.groupsOf h) = none ∧
        st1 = { st with cache := Function.update st.cache (h, A.groupsOf h) (some ⟨c, none⟩) }) := by
  simp only [verifyAt, StateT.run] at hm
  cases hc : st.cache (h, A.groupsOf h) with
  | some e =>
      simp only [hc, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      exact Or.inl ⟨e, rfl, hm.1, hm.2⟩
  | none =>
      simp only [hc, liftM, monadLift_self] at hm
      rw [mem_support_bind_iff] at hm
      obtain ⟨c', _, hm⟩ := hm
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact Or.inr ⟨rfl, rfl⟩

/-- The verifier's loop. -/
noncomputable abbrev loop (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type} {n : ℕ}
    (hs : Fin n → H) : StateT (GState F G H σ) ProbComp (Fin n → F) :=
  seqFin fun i => verifyAt (sp := unifSpec) A (hs i)

/-- The loop keeps the basis and every entry, adds only entries without explanation, and returns
the challenge cached at each of its inputs. -/
theorem loop_spec (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type} :
    ∀ (n : ℕ) (hs : Fin n → H) (st : GState F G H σ) (ω : Fin n → F) (st' : GState F G H σ),
      (ω, st') ∈ support ((loop A hs).run st) →
      st'.basis = st.basis ∧ (∀ key e, st.cache key = some e → st'.cache key = some e) ∧
        (∀ key e, st'.cache key = some e → st.cache key = some e ∨ e.expl = none) ∧
        ∀ i, ∃ e, st'.cache (hs i, A.groupsOf (hs i)) = some e ∧ e.chal = ω i
  | 0, hs, st, ω, st', h => by
      simp only [loop, seqFin, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, fun _ _ he => he, fun _ _ he => Or.inl he, fun i => i.elim0⟩
  | n + 1, hs, st, ω, st', h => by
      simp only [loop, seqFin, StateT.run_bind, StateT.run_pure] at h
      rw [mem_support_bind_iff] at h
      obtain ⟨⟨a, st1⟩, h1, h⟩ := h
      rw [mem_support_bind_iff] at h
      obtain ⟨⟨r, st2⟩, h2, h⟩ := h
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨hω, hst⟩ := h
      subst hω
      rw [hst]
      obtain ⟨hb2, hp2, hn2, hc2⟩ := loop_spec A n (fun i => hs i.succ) st1 r st2 h2
      have hv := verifyAt_spec A (hs 0) st a st1 h1
      -- facts of the first step
      have hb1 : st1.basis = st.basis := by
        rcases hv with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      have hp1 : ∀ key e, st.cache key = some e → st1.cache key = some e := by
        intro key e he
        rcases hv with ⟨_, _, _, rfl⟩ | ⟨hnone, rfl⟩
        · exact he
        · by_cases hk : key = (hs 0, A.groupsOf (hs 0))
          · subst hk; rw [hnone] at he; cases he
          · simpa [Function.update_of_ne hk] using he
      have hn1 : ∀ key e, st1.cache key = some e → st.cache key = some e ∨ e.expl = none := by
        intro key e he
        rcases hv with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inl he
        · by_cases hk : key = (hs 0, A.groupsOf (hs 0))
          · subst hk
            simp only [Function.update_self, Option.some.injEq] at he
            exact Or.inr (by rw [← he])
          · exact Or.inl (by simpa [Function.update_of_ne hk] using he)
      have hc1 : ∃ e, st1.cache (hs 0, A.groupsOf (hs 0)) = some e ∧ e.chal = a := by
        rcases hv with ⟨e, he, rfl, rfl⟩ | ⟨_, rfl⟩
        · exact ⟨e, he, rfl⟩
        · exact ⟨⟨a, none⟩, by simp, rfl⟩
      refine ⟨hb2.trans hb1, fun key e he => hp2 key e (hp1 key e he), fun key e he => ?_,
        fun i => ?_⟩
      · rcases hn2 key e he with h1' | h1'
        · exact hn1 key e h1'
        · exact Or.inr h1'
      · refine Fin.cases ?_ (fun j => ?_) i
        · obtain ⟨e, he, hea⟩ := hc1
          exact ⟨e, hp2 _ e he, by simpa using hea⟩
        · obtain ⟨e, he, hea⟩ := hc2 j
          exact ⟨e, he, by simpa using hea⟩

/-- **The verifier's bad challenge**: for targets `τ`, the loop's challenge at a first occurrence of
an uncached input equals its target with probability at most `n/N`. -/
theorem loop_bad [Fintype F] (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type} :
    ∀ (n : ℕ) (hs : Fin n → H) (τ : Fin n → F) (st : GState F G H σ),
      Pr{let p ← (loop A hs).run st}[∃ j, st.cache (hs j, A.groupsOf (hs j)) = none ∧
          (∀ j', j' < j → hs j' ≠ hs j) ∧ p.1 j = τ j] ≤ (n : ℝ≥0∞) / Fintype.card F
  | 0, hs, τ, st => by
      refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun p _ h => ?_) zero_le
      obtain ⟨j, _⟩ := h
      exact j.elim0
  | n + 1, hs, τ, st => by
      simp only [loop, seqFin, StateT.run_bind, bind_pure_comp, StateT.run_map]
      have htail : ∀ p ∈ support ((verifyAt (sp := unifSpec) A (hs 0)).run st),
          ¬ (st.cache (hs 0, A.groupsOf (hs 0)) = none ∧ p.1 = τ 0) →
          Pr{let y ← (fun q => (Fin.cons p.1 q.1, q.2)) <$>
              (seqFin fun i => verifyAt (sp := unifSpec) A (hs i.succ)).run p.2}[
            ∃ j, st.cache (hs j, A.groupsOf (hs j)) = none ∧ (∀ j', j' < j → hs j' ≠ hs j) ∧
              y.1 j = τ j] ≤ (n : ℝ≥0∞) / Fintype.card F := by
        intro p hp hp0
        rw [prEvent_map]
        refine le_trans (prEvent_mono_of_support _ _ _ fun q _ hq => ?_)
          (loop_bad A n (fun i => hs i.succ) (fun i => τ i.succ) p.2)
        obtain ⟨j, hj, hfirst, hjt⟩ := hq
        revert hj hfirst hjt
        refine Fin.cases (fun hj _ hjt => (hp0 ⟨hj, by simpa using hjt⟩).elim) (fun j hj hfirst hjt => ?_) j
        refine ⟨j, ?_, fun j' hj' => hfirst j'.succ (Fin.succ_lt_succ_iff.mpr hj'),
          by simpa using hjt⟩
        have hne : (hs j.succ, A.groupsOf (hs j.succ)) ≠ (hs 0, A.groupsOf (hs 0)) := by
          intro he
          exact hfirst 0 (Fin.succ_pos j) (Prod.mk.inj he).1.symm
        rcases verifyAt_spec A (hs 0) st p.1 p.2 hp with ⟨_, _, _, h2⟩ | ⟨_, h2⟩
        · rw [h2]; exact hj
        · rw [h2]; simpa [Function.update_of_ne hne] using hj
      refine (prEvent_bind_le_prEvent_add_of_support _ _ _ _ htail).trans ?_
      have hfirst : Pr{let p ← (verifyAt (sp := unifSpec) A (hs 0)).run st}[
          st.cache (hs 0, A.groupsOf (hs 0)) = none ∧ p.1 = τ 0] ≤
          (Fintype.card F : ℝ≥0∞)⁻¹ := by
        cases hc : st.cache (hs 0, A.groupsOf (hs 0)) with
        | some e => simp
        | none =>
            simp only [verifyAt, StateT.run, hc, liftM, monadLift_self, true_and,
              bind_pure_comp, prEvent_map]
            exact (SampleableType.prEvent_uniformSample_eq_singleton (τ 0)).le
      refine (add_le_add hfirst le_rfl).trans (le_of_eq ?_)
      rw [Nat.cast_succ, ENNReal.add_div, add_comm, one_div]

end Agm
