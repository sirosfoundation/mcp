-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree1.Facts

/-!
# P4.9 (XT₁) The extractor against the positional run: lift, outputs, cost

* `treeAlg_evalDistEq`: under the fixed-tape reset policy the extractor is the tree algorithm
  on one random eager table of the positional run (VCV-io's `attempt_eagerTable`);
* `treeAlg_good`: every output has `ok` and right witnesses (`treeCore_shape`, `good_of_sel`);
* `treeAlg_cost`: at most `1 + (q + M)·Σ_t need_t ≤ 1 + (q + M)·ℓ·Σ_t (K_t − 1)` runs
  (`treeTable_cost`, `need_le_size`).
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Socket

open Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- The extractor's output on a table run's result. -/
def treeOut (S : StarSetting M Stmt Proof Commit H Chal Out) {q n : ℕ}
    (Lay : TreeLayout M Chal Out n) :
    Option ((Fin (q + M) → Chal) × RunOut M q Out × (Fin n → List (Chal × RunOut M q Out))) ×
      ℕ → Option (Out × ((t : Fin n) → (Lay.proof t).Wit S)) × ℕ :=
  fun z => (z.1.map fun r => (r.2.1.out, fun t => buildWit S r.2.1.out (r.2.2 t) (Lay.proof t)),
    z.2)

/-- The tree algorithm on a table of run outputs, with its count. -/
noncomputable def treeTableRun (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ}
    (Lay : TreeLayout M Chal Out n) (q : ℕ) (F : (Fin (q + M) → Chal) → RunOut M q Out) :
    ProbComp (Option ((Fin (q + M) → Chal) × RunOut M q Out ×
      (Fin n → List (Chal × RunOut M q Out))) × ℕ) :=
  (simulateQ (coins (S := ℕ) + counted F)
    (treeCore Lay.proof (accRun S) (fun i r => r.idx i) (verRun S))).run 0

omit [DecidableEq H] [Inhabited Chal] in
theorem treeAlg_run (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ}
    (Lay : TreeLayout M Chal Out n) (q : ℕ) (F : (Fin (q + M) → Chal) → RunOut M q Out) :
    (simulateQ (coins (S := ℕ) + counted F) (treeAlg S Lay q)).run 0 =
      treeOut S Lay <$> treeTableRun S Lay q F := by
  rw [treeAlg, simulateQ_map, StateT.run_map]
  rfl

/-- **The lift.** -/
theorem treeAlg_evalDistEq (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ}
    (Lay : TreeLayout M Chal Out n) (Pv : OracleComp (ProverSpec H Chal) Out) (q : ℕ) :
    Rewinding.fixedTape.attempt (posRun S Pv q) (treeAlg S Lay q) =ᵈ (do
      let F ← fixedTape.eagerTable (posRun S Pv q)
      treeOut S Lay <$> treeTableRun S Lay q F) := by
  have h := ResetPolicy.attempt_eagerTable fixedTape (posRun S Pv q) (treeAlg S Lay q)
  simp only [treeAlg_run] at h
  exact h

/-- **Every output has `ok` and right witnesses.** -/
theorem treeAlg_good (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ}
    (Lay : TreeLayout M Chal Out n) {ℓ : ℕ} (hone : ∀ t, (Lay.proof t).OneRound)
    (hcons : ∀ t, (Lay.proof t).Consistent S) (hbnd : ∀ t, (Lay.proof t).Bounded ℓ)
    (Pv : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
    {r : Option (Out × ((t : Fin n) → (Lay.proof t).Wit S)) × ℕ}
    (hr : r ∈ support (Rewinding.fixedTape.attempt (posRun S Pv q) (treeAlg S Lay q)))
    {o : Out} {ws : (t : Fin n) → (Lay.proof t).Wit S} (hr1 : r.1 = some (o, ws)) :
    S.ok o = true ∧ ∀ t, (Lay.proof t).Good S o (ws t) := by
  choose e he using fun t => (Lay.proof t).entry_exists (hbnd t)
  rw [support_eq_of_evalDistEq (treeAlg_evalDistEq S Lay Pv q), mem_support_bind_iff] at hr
  obtain ⟨F, hF, hr⟩ := hr
  rw [support_map, Set.mem_image] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  cases hz1 : z.1 with
  | none => simp [treeOut, hz1] at hr1
  | some y =>
    obtain ⟨c, b, rs⟩ := y
    simp only [treeOut, hz1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr1
    obtain ⟨rfl, rfl⟩ := hr1
    obtain ⟨rfl, hacc, hrounds⟩ := treeCore_shape F Lay.proof (accRun S)
      (fun i r => r.idx i) (verRun S) e he hz hz1
    refine ⟨accRun_ok S hacc, fun t => ?_⟩
    obtain ⟨j, hj, hlen, hall, hpw, -⟩ := hrounds t
    exact good_of_sel S Pv hF hacc (Lay.proof t) (hcons t) (hbnd t) (hone t) (he t) hj
      (rs t) hlen (fun y hy => ⟨⟨(hall y hy).1, (hall y hy).2.1, (hall y hy).2.2.1,
        (hall y hy).2.2.2.1⟩, (hall y hy).2.2.2.2⟩) hpw

/-- **The cost of the extractor.** -/
theorem treeAlg_cost (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ}
    (Lay : TreeLayout M Chal Out n) {ℓ : ℕ} (hone : ∀ t, (Lay.proof t).OneRound)
    (hbnd : ∀ t, (Lay.proof t).Bounded ℓ) (Pv : OracleComp (ProverSpec H Chal) Out) (q : ℕ) :
    expRuns (Rewinding.fixedTape.attempt (posRun S Pv q) (treeAlg S Lay q)) ≤
      1 + (q + M) * ℓ * ∑ t, ((Lay.proof t).size - 1 : ℝ≥0∞) := by
  choose e he using fun t => (Lay.proof t).entry_exists (hbnd t)
  rw [expRuns_eq_expectedCalls,
    expectedCalls_eq_of_evalDistEq (treeAlg_evalDistEq S Lay Pv q)]
  let : MeasurableSpace ((Fin (q + M) → Chal) → RunOut M q Out) := ⊤
  rw [expectedCalls_bind]
  calc _ ≤ ∫⁻ _F, (1 + ((q + M : ℕ) * ∑ t, (Lay.proof t).need : ℝ≥0∞))
        ∂𝒟[fixedTape.eagerTable (posRun S Pv q)] := by
        refine lintegral_mono fun F => ?_
        have hm := expectedCalls_map_output (fun y : Option ((Fin (q + M) → Chal) ×
            RunOut M q Out × (Fin n → List (Chal × RunOut M q Out))) =>
            y.map fun r => (r.2.1.out, fun t => buildWit S r.2.1.out (r.2.2 t) (Lay.proof t)))
          (treeTableRun S Lay q F)
        rw [show treeOut S Lay = fun z => (z.1.map fun r => (r.2.1.out, fun t =>
          buildWit S r.2.1.out (r.2.2 t) (Lay.proof t)), z.2) from rfl, hm]
        exact treeTable_cost F Lay.proof (accRun S) (fun i r => r.idx i) (verRun S) e he
          (accRun_hT S F)
    _ = 1 + ((q + M : ℕ) * ∑ t, (Lay.proof t).need : ℝ≥0∞) := by
        rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]
    _ ≤ _ := by
        rw [mul_assoc]
        push_cast
        gcongr
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t _ => (Lay.proof t).need_le_size (hbnd t) (hone t)

end Socket
