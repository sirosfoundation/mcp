-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree1.Parts

/-!
# P4.9′ (XT₁) The cost of the one-round extractor in `K′`

* `treeAlg_cost_need`: at most `1 + (q + M)·Σ_t need_t` complete runs (`treeTable_cost`);
* `LayoutProof.need_eq_sizeK'`: for a proof with one round, `need = K′ − 1` (`ell` for a pair,
  `(k − 1)·ell` for a one-round tree);
* `treeAlg_costK'`: at most `1 + (q + M)·Σ_t (K′_t − 1)` complete runs, the cost of (XT′).
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Socket

open Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **The cost of the extractor in `need`.** -/
theorem treeAlg_cost_need (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ}
    (Lay : TreeLayout M Chal Out n) {ℓ : ℕ} (hbnd : ∀ t, (Lay.proof t).Bounded ℓ)
    (Pv : OracleComp (ProverSpec H Chal) Out) (q : ℕ) :
    expRuns (Rewinding.fixedTape.attempt (posRun S Pv q) (treeAlg S Lay q)) ≤
      1 + ((q + M : ℕ) * ∑ t, (Lay.proof t).need : ℝ≥0∞) := by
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
    _ = _ := by rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]

omit [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal] in
/-- **With one round, `need = K′ − 1`.** -/
theorem LayoutProof.need_eq_sizeK' (lp : LayoutProof M Chal Out) (h1 : lp.OneRound) :
    (lp.need : ℝ≥0∞) = (lp.sizeK' : ℝ≥0∞) - 1 := by
  cases lp with
  | pair i κ =>
    simp only [LayoutProof.need, LayoutProof.sizeK', Nat.cast_add, Nat.cast_one]
    exact (ENNReal.add_sub_cancel_right one_ne_top).symm
  | tree μ rnd ts _ _ _ _ _ _ =>
    simp only [LayoutProof.OneRound] at h1
    subst h1
    have h : (0 : ℕ) < 1 := Nat.one_pos
    have e0 : (⟨0, h⟩ : Fin 1) = 0 := rfl
    simp only [LayoutProof.need, LayoutProof.sizeK', treeSizeK', h, dite_true,
      Fin.prod_univ_one, e0, Nat.cast_add, Nat.cast_one]
    exact (ENNReal.add_sub_cancel_right one_ne_top).symm

/-- **The cost of the extractor in `K′`**, for one-round layouts. -/
theorem treeAlg_costK' (S : StarSetting M Stmt Proof Commit H Chal Out) {n : ℕ}
    (Lay : TreeLayout M Chal Out n) {ℓ : ℕ} (hone : ∀ t, (Lay.proof t).OneRound)
    (hbnd : ∀ t, (Lay.proof t).Bounded ℓ) (Pv : OracleComp (ProverSpec H Chal) Out) (q : ℕ) :
    expRuns (Rewinding.fixedTape.attempt (posRun S Pv q) (treeAlg S Lay q)) ≤
      1 + (q + M) * ∑ t, ((Lay.proof t).sizeK' - 1 : ℝ≥0∞) := by
  refine (treeAlg_cost_need S Lay hbnd Pv q).trans (le_of_eq ?_)
  rw [Nat.cast_sum]
  push_cast
  congr 2
  exact Finset.sum_congr rfl fun t _ => (Lay.proof t).need_eq_sizeK' (hone t)

end Socket
