-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Table.Star
import Star.PosRun.Prefix
import VCVio.CryptoFoundations.Rewinding.Eager

/-!
# 4.1 The lift: frozen reruns are one random table

* `starExtractor_evalDistEq`: by VCV-io's `attempt_eagerTable`, the extractor is equal in
  distribution to drawing the eager table `F` of `posRun` under `fixedTape` and running the star
  algorithm on `F` (`tableRun S q F`), mapped to the extractor's output (`algOut`).
* Per table, `tableRun S q F` is the run of `tableStar F (accRun S) (·.idx ·) (verRun S)` before
  its output map (`tableStar_eq`); the hypothesis of (T) holds for every table (`accRun_hT`).
* `run_starCore_shape`: the shape of an output of the table run, before any output map.
* `eagerTable_entry`: each entry of the eager table is a run of `posRun`.
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

/-- Proof `i`'s verifier on a run's output with challenge `x`. -/
def verRun [DecidableEq Chal] (S : StarSetting m Stmt Proof Commit H Chal Out) {q : ℕ}
    (i : Fin m) (r : RunOut m q Out) (x : Chal) : Bool :=
  (S.fs i).accepts (S.stmt i r.out) (S.proof i r.out) x

/-- The star algorithm on a table of run outputs, with its count. -/
noncomputable def tableRun [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (q : ℕ)
    (F : (Fin (q + m) → Chal) → RunOut m q Out) :
    ProbComp (Option ((Fin (q + m) → Chal) × RunOut m q Out × (Fin m → Chal × RunOut m q Out)) ×
      ℕ) :=
  (simulateQ (coins (S := ℕ) + counted F) (starCore (accRun S) (fun i r => r.idx i)
    (verRun S))).run 0

/-- The extractor's output: the base output and, per proof, the proof of its rerun. -/
def algOut (S : StarSetting m Stmt Proof Commit H Chal Out) {q : ℕ}
    (r : (Fin (q + m) → Chal) × RunOut m q Out × (Fin m → Chal × RunOut m q Out)) :
    Out × ((i : Fin m) → Proof i) :=
  (r.2.1.out, fun i => S.proof i (r.2.2 i).2.out)

/-- The extractor's output map on a table run's result. -/
def outMap (S : StarSetting m Stmt Proof Commit H Chal Out) {q : ℕ} :
    Option ((Fin (q + m) → Chal) × RunOut m q Out × (Fin m → Chal × RunOut m q Out)) × ℕ →
      Option (Out × ((i : Fin m) → Proof i)) × ℕ :=
  fun z => (z.1.map (algOut S), z.2)

section lift

variable [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]

theorem starAlg_run (S : StarSetting m Stmt Proof Commit H Chal Out) (q : ℕ)
    (F : (Fin (q + m) → Chal) → RunOut m q Out) :
    (simulateQ (coins (S := ℕ) + counted F) (starAlg S q)).run 0 =
      outMap S <$> tableRun S q F := by
  rw [starAlg, simulateQ_map, StateT.run_map]
  rfl

theorem tableStar_eq (S : StarSetting m Stmt Proof Commit H Chal Out) (q : ℕ)
    (F : (Fin (q + m) → Chal) → RunOut m q Out) :
    tableStar F (accRun S) (fun i r => r.idx i) (verRun S) =
      (fun z => (z.1.map fun r => (r.1, fun i => (r.2.2 i).2), z.2)) <$> tableRun S q F :=
  rfl

/-- **The lift.** -/
theorem starExtractor_evalDistEq [DecidableEq H] [Inhabited Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (P : OracleComp (ProverSpec H Chal) Out)
    (q : ℕ) :
    starExtractor S P q =ᵈ (do
      let F ← fixedTape.eagerTable (posRun S P q)
      outMap S <$> tableRun S q F) := by
  have h := ResetPolicy.attempt_eagerTable fixedTape (posRun S P q) (starAlg S q)
  simp only [starAlg_run] at h
  exact h

end lift

/-- An accepted run output is accepted by every proof at its own position. -/
theorem accRun_hT [DecidableEq Chal] (S : StarSetting m Stmt Proof Commit H Chal Out) {q : ℕ}
    (F : (Fin (q + m) → Chal) → RunOut m q Out) :
    ∀ c, accRun S c (F c) = true →
      ∀ i, ∃ j, (F c).idx i = some j ∧ verRun S i (F c) (c j) = true := by
  intro c h i
  simp only [accRun, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const] at h
  have hi := h.2 i
  cases hj : (F c).idx i with
  | none => rw [hj] at hi; cases hi
  | some j =>
      rw [hj] at hi
      simp only [goodAt, hj, decide_true, Bool.true_and] at hi
      exact ⟨j, rfl, hi⟩

theorem accRun_ok [DecidableEq Chal] (S : StarSetting m Stmt Proof Commit H Chal Out) {q : ℕ}
    {c : Fin (q + m) → Chal} {r : RunOut m q Out} (h : accRun S c r = true) :
    S.ok r.out = true := by
  simp only [accRun, Bool.and_eq_true] at h
  exact h.1

/-- **The shape of a table run's output.** -/
theorem run_starCore_shape {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
    {P m' : ℕ} {α : Type} (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
    (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)
    {z : Option ((Fin P → Chal) × α × (Fin m' → Chal × α)) × ℕ}
    (hz : z ∈ support ((simulateQ (coins (S := ℕ) + counted T) (starCore acc idx ver)).run 0))
    {c : Fin P → Chal} {b : α} {rs : Fin m' → Chal × α} (h : z.1 = some (c, b, rs)) :
    b = T c ∧ acc c (T c) = true ∧ ∀ i, ∃ j, idx i (T c) = some j ∧ (rs i).1 ≠ c j ∧
      (rs i).2 = T (Function.update c j (rs i).1) ∧ idx i (rs i).2 = some j ∧
        ver i (rs i).2 (rs i).1 = true := by
  rw [run_starCore, mem_support_bind_iff] at hz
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
        roundAt_sound T idx ver c' (T c') i s₁ hz₁ (x := (rs' i).1) (a := (rs' i).2) (by rw [h₁])
      exact ⟨j, hj, hx, ha, hidx, hver⟩
  · rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    cases h

theorem coins_run_any {σ β : Type} (oa : ProbComp β) (s : σ) :
    (simulateQ (coins (S := σ)) oa).run s = (·, s) <$> oa := by
  simp [coins, simulateQ_liftTarget]

/-- **Each entry of the eager table is a run of `posRun`.** -/
theorem eagerTable_entry [DecidableEq H] [Inhabited Chal] [Fintype Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (P : OracleComp (ProverSpec H Chal) Out)
    (q : ℕ) (c : Fin (q + m) → Chal) :
    ((fun F => F c) <$> fixedTape.eagerTable (posRun S P q)) =ᵈ posRun S P q c := by
  refine (ResetPolicy.eagerTable_marginal fixedTape (posRun S P q) c).trans ?_
  change (do (simulateQ (coins (S := Unit)) (posRun S P q c)).run' (← pure ())) =ᵈ _
  rw [StateT.run'_eq, coins_run_any, Functor.map_map]
  simp

end Star
