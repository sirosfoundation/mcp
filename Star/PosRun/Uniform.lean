-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.PosRun
import VCVio.OracleComp.ProbComp.IndepProductEvents

/-!
# 2.4 Positional answers from a uniform vector are uniform answers

`posImpl_uniform`: a computation on the wrapped oracle (`unifSpec + (Unit →ₒ Chal)`) with at most
`n` challenge queries, whose challenge queries are answered by position from a uniform vector of
length `n` (`answerTape`, VCV-io's independent product of `$ᵗ Chal`), is equal in distribution to
the computation itself under uniform answers. The induction follows VCV-io's
`evalDist_run_randomOracle_eq_tapeList` (`RandomOracle/Tape.lean`): a coin is swapped past the
vector (`EvalDistEq.bind_bind_swap`); a challenge consumes the head of the vector
(`answerTape_succ`), and the rest of the run reads the tail (`posImpl_cons_run`).

`uniformSample_evalDistEq_answerTape`: the uniform vector `$ᵗ (Fin L → Chal)` is the tape.
-/

open OracleComp OracleSpec AnswerTape

namespace Star

variable {Chal : Type} [Inhabited Chal]

theorem posImpl_inl_run {n : ℕ} (c : Fin n → Chal) (k t : ℕ) :
    (posImpl c (.inl k)).run t =
      (fun u => (u, t)) <$> (liftM (unifSpec.query k) : ProbComp (Fin (k + 1))) := by
  simp [posImpl]

theorem posImpl_inr_run {n : ℕ} (c : Fin n → Chal) (t : ℕ) :
    (posImpl c (.inr ())).run t = pure (posAnswer c t, t + 1) := by
  simp [posImpl]

theorem posAnswer_cons_zero {n : ℕ} (x : Chal) (d : Fin n → Chal) :
    posAnswer (Fin.cons x d : Fin (n + 1) → Chal) 0 = x := by
  simp [posAnswer]

theorem posAnswer_cons_succ {n : ℕ} (x : Chal) (d : Fin n → Chal) (t : ℕ) :
    posAnswer (Fin.cons x d : Fin (n + 1) → Chal) (t + 1) = posAnswer d t := by
  unfold posAnswer
  by_cases ht : t < n
  · have h1 : t + 1 < n + 1 := by omega
    simp only [h1, ht, ↓reduceDIte]
    exact Fin.cons_succ (α := fun _ => Chal) x d ⟨t, ht⟩
  · have h1 : ¬ t + 1 < n + 1 := by omega
    simp only [h1, ht, ↓reduceDIte]

/-- Answering by position from `x :: d` at counter `t + 1` is answering from `d` at `t`. -/
theorem posImpl_cons_run {n : ℕ} (x : Chal) (d : Fin n → Chal) {β : Type}
    (ob : OracleComp (FiatShamir.Fork.wrappedSpec Chal) β) (t : ℕ) :
    (simulateQ (posImpl (Fin.cons x d : Fin (n + 1) → Chal)) ob).run (t + 1) =
      (fun z => (z.1, z.2 + 1)) <$> (simulateQ (posImpl d) ob).run t := by
  induction ob using OracleComp.inductionOn generalizing t with
  | pure a => simp
  | query_bind q f ih =>
    rcases q with k | u
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, posImpl_inl_run,
        bind_map_left, map_bind, ih]
    · cases u
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, posImpl_inr_run,
        pure_bind, posAnswer_cons_succ, ih]

section uniform

variable [UniformAnswerMeasure (Unit →ₒ Chal)]

omit [Inhabited Chal] in
theorem coin_evalDistEq (k : ℕ) :
    (liftM (unifSpec.query k) : ProbComp (Fin (k + 1))) =ᵈ
      (liftM ((FiatShamir.Fork.wrappedSpec Chal).query (.inl k)) :
        OracleComp (FiatShamir.Fork.wrappedSpec Chal) (Fin (k + 1))) := by
  let : MeasurableSpace (Fin (k + 1)) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [evalDist_liftM_unifSpec_query]
  exact (evalDist_liftM_query_uniform (spec := FiatShamir.Fork.wrappedSpec Chal) (.inl k)).symm

omit [Inhabited Chal] in
theorem challenge_evalDistEq [SampleableType Chal] :
    ($ᵗ Chal : ProbComp Chal) =ᵈ
      (liftM ((FiatShamir.Fork.wrappedSpec Chal).query (.inr ())) :
        OracleComp (FiatShamir.Fork.wrappedSpec Chal) Chal) := by
  let : MeasurableSpace Chal := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [SampleableType.evalDist_uniformSample]
  exact (evalDist_liftM_query_uniform (spec := FiatShamir.Fork.wrappedSpec Chal) (.inr ())).symm

/-- **Positional answers from a uniform vector are uniform answers**, for a computation with at
most `n` challenge queries. -/
theorem posImpl_uniform [SampleableType Chal] {β : Type} (oa : OracleComp (FiatShamir.Fork.wrappedSpec Chal) β) :
    ∀ n, IsQueryBoundP oa (fun t => t.isRight = true) n →
      (do let d ← answerTape Chal n; (simulateQ (posImpl d) oa).run' 0) =ᵈ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro n _
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    refine (EvalDistEq.bind_const (answerTape Chal n) (pure a)).trans ?_
    exact EvalDistEq.of_forall_prEvent_eq fun p => by classical simp
  | query_bind q f ih =>
    intro n hn
    rw [isQueryBoundP_query_bind_iff] at hn
    rcases q with k | u
    · have hl : ∀ d : Fin n → Chal,
          (simulateQ (posImpl d) (liftM ((FiatShamir.Fork.wrappedSpec Chal).query (.inl k)) >>=
            f)).run' 0 = (liftM (unifSpec.query k) : ProbComp (Fin (k + 1))) >>= fun u =>
              (simulateQ (posImpl d) (f u)).run' 0 := fun d => by
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
          posImpl_inl_run]
        simp [StateT.run'_eq]
      simp only [hl]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind (coin_evalDistEq k) fun u => ih u n (by simpa using hn.2 u)
    · cases u
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hn.1; simp at this; omega⟩
      have hr : ∀ (x : Chal) (d : Fin n' → Chal),
            (simulateQ (posImpl (Fin.cons x d : Fin (n' + 1) → Chal))
            (liftM ((FiatShamir.Fork.wrappedSpec Chal).query (.inr ())) >>= f)).run' 0 =
            (simulateQ (posImpl d) (f x)).run' 0 := fun x d => by
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
          posImpl_inr_run, pure_bind, posAnswer_cons_zero, posImpl_cons_run]
        simp [StateT.run'_eq]
      rw [answerTape_succ]
      simp only [bind_assoc, pure_bind, hr]
      exact EvalDistEq.bind challenge_evalDistEq fun x => ih x n' (by simpa using hn.2 x)

end uniform

omit [Inhabited Chal] in
/-- The uniform vector is the tape of independent uniform draws. -/
theorem uniformSample_evalDistEq_answerTape [SampleableType Chal] (L : ℕ) :
    ($ᵗ (Fin L → Chal) : ProbComp (Fin L → Chal)) =ᵈ answerTape Chal L := by
  let : MeasurableSpace Chal := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [SampleableType.evalDist_uniformSample, answerTape, evalDist_mOfFn_const_uniform]
  exact SampleableType.evalDist_uniformSample

end Star
