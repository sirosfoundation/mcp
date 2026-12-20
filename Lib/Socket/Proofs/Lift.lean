-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Table.Cost
import Star.Lift

/-!
# P1.7 The lift: the socket extractor is the compatible star algorithm on one random table

As `Star/Lift.lean`, with `compatCore` in place of `starCore`:
* `socketExtractor_evalDistEq`: by VCV-io's `attempt_eagerTable`, the socket extractor is equal in
  distribution to drawing the eager table `F` of `posRun` and running the compatible star
  algorithm on `F` (`ctableRun`), mapped to the extractor's output (`Star.outMap`);
* `compatTable_eq`: per table, `ctableRun` is the run of `compatTable F (accRun S) … (verRun S)`
  before its output map;
* `run_compatCore_shape`: the shape of an output of the table run.
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Socket

open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

/-- The compatible star algorithm on a table of run outputs, with its count. -/
noncomputable def ctableRun [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (compat : Fin m → Chal → Chal → Bool)
    (q : ℕ) (F : (Fin (q + m) → Chal) → RunOut m q Out) :
    ProbComp (Option ((Fin (q + m) → Chal) × RunOut m q Out × (Fin m → Chal × RunOut m q Out)) ×
      ℕ) :=
  (simulateQ (coins (S := ℕ) + counted F) (compatCore (accRun S) (fun i r => r.idx i)
    (verRun S) compat)).run 0

section lift

variable [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]

theorem compatAlg_run (S : StarSetting m Stmt Proof Commit H Chal Out)
    (compat : Fin m → Chal → Chal → Bool) (q : ℕ)
    (F : (Fin (q + m) → Chal) → RunOut m q Out) :
    (simulateQ (coins (S := ℕ) + counted F) (compatAlg S compat q)).run 0 =
      outMap S <$> ctableRun S compat q F := by
  rw [compatAlg, simulateQ_map, StateT.run_map]
  rfl

theorem compatTable_eq (S : StarSetting m Stmt Proof Commit H Chal Out)
    (compat : Fin m → Chal → Chal → Bool) (q : ℕ)
    (F : (Fin (q + m) → Chal) → RunOut m q Out) :
    compatTable F (accRun S) (fun i r => r.idx i) (verRun S) compat =
      (fun z => (z.1.map fun r => (r.1, fun i => (r.2.2 i).2), z.2)) <$>
        ctableRun S compat q F :=
  rfl

/-- **The lift.** -/
theorem socketExtractor_evalDistEq [DecidableEq H] [Inhabited Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (compat : Fin m → Chal → Chal → Bool)
    (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ) :
    socketExtractor S compat P q =ᵈ (do
      let F ← fixedTape.eagerTable (posRun S P q)
      outMap S <$> ctableRun S compat q F) := by
  have h := ResetPolicy.attempt_eagerTable fixedTape (posRun S P q) (compatAlg S compat q)
  simp only [compatAlg_run] at h
  exact h

end lift

/-- **The shape of a compatible table run's output.** -/
theorem run_compatCore_shape {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
    {P m' : ℕ} {α : Type} (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
    (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)
    (compat : Fin m' → Chal → Chal → Bool)
    {z : Option ((Fin P → Chal) × α × (Fin m' → Chal × α)) × ℕ}
    (hz : z ∈ support ((simulateQ (coins (S := ℕ) + counted T)
      (compatCore acc idx ver compat)).run 0))
    {c : Fin P → Chal} {b : α} {rs : Fin m' → Chal × α} (h : z.1 = some (c, b, rs)) :
    b = T c ∧ acc c (T c) = true ∧ ∀ i, ∃ j, idx i (T c) = some j ∧ (rs i).1 ≠ c j ∧
      compat i (c j) (rs i).1 = true ∧
      (rs i).2 = T (Function.update c j (rs i).1) ∧ idx i (rs i).2 = some j ∧
        ver i (rs i).2 (rs i).1 = true := by
  rw [run_compatCore, mem_support_bind_iff] at hz
  obtain ⟨c', -, hz⟩ := hz
  split_ifs at hz with hacc
  · rw [support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    cases hy1 : y.1 with
    | none => simp [hy1] at h
    | some rs' =>
      simp only [hy1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨rfl, hacc, fun i => ?_⟩
      obtain ⟨s₁, z₁, hz₁, h₁⟩ := untilFail_sound T _ 1 hy rs' hy1 i
      obtain ⟨j, hj, hx, ha, hidx, hver⟩ :=
        roundAt_sound T idx (verB idx ver compat c' (T c')) c' (T c') i s₁ hz₁
          (x := (rs' i).1) (a := (rs' i).2) (by rw [h₁])
      simp only [verB, hj, Bool.and_eq_true] at hver
      exact ⟨j, hj, hx, hver.2, ha, hidx, hver.1⟩
  · rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    cases h

end Socket
