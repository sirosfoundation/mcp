-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.FirstAccepting.Lift

/-! The positional run count with a separate charge per possible pivot.
This is the counting argument of Star.tableStar_cost_sharp, retaining
its sum over positions instead of applying the same cap to every cell.
An inactive position costs nothing even on a table with old reads. -/

namespace DeviceBinding.SharpDate.Replay.Pivot

open OracleComp OracleSpec ENNReal Rewinding MeasureTheory Star Socket

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] {P m' : ℕ}
  {α : Type} (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
  (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)

theorem weighted (compat : Fin m' → Chal → Chal → Bool)
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    (weight : Fin P → ℕ)
    (hd : ∀ j c,
      {i : Fin m' | ∃ x, idx i (T (Function.update c j x)) = some j}.ncard ≤ weight j) :
    expRuns (FirstAccepting.table T acc idx ver compat) ≤ 1 + ∑ j, (weight j : ℝ≥0∞) := by
  classical
  have he : expRuns (FirstAccepting.table T acc idx ver compat) =
      expRuns (tableStar T acc idx ver) := by
    unfold expRuns
    rw [FirstAccepting.table_count_eq T acc idx ver compat]
  rw [he]
  rw [expRuns_eq_expectedCalls, tableStar]
  have hm := expectedCalls_map_output
    (fun y : Option ((Fin P → Chal) × α × (Fin m' → Chal × α)) =>
      y.map fun r => (r.1, fun i => (r.2.2 i).2))
    ((simulateQ (coins (S := ℕ) + counted T) (starCore acc idx ver)).run 0)
  beta_reduce at hm
  rw [hm, run_starCore]
  let : MeasurableSpace (Fin P → Chal) := ⊤
  rw [expectedCalls_bind, lintegral_fintype]
  simp only [SampleableType.evalDist_uniformSample_singleton]
  set w := (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹
  have hw : ∑ _c : Fin P → Chal, w * 1 = 1 := by
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  calc _ ≤ ∑ c, (1 + ∑ i, ∑ j, (if acc c (T c) = true ∧ idx i (T c) = some j then
          (Fintype.card Chal : ℝ≥0∞) / (goodSet T idx ver i j c).card else 0)) * w :=
        Finset.sum_le_sum fun c _ => by gcongr; exact expectedCalls_cont_le T acc idx ver hT c
    _ = ∑ c, w * 1 + ∑ j, ∑ c, w * ∑ i, (if acc c (T c) = true ∧ idx i (T c) = some j then
          (Fintype.card Chal : ℝ≥0∞) / (goodSet T idx ver i j c).card else 0) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun c _ => by rw [one_mul, mul_one]
        · calc _ = ∑ c, ∑ j, ∑ i, (if acc c (T c) = true ∧ idx i (T c) = some j then
                (Fintype.card Chal : ℝ≥0∞) / (goodSet T idx ver i j c).card else 0) * w :=
                Finset.sum_congr rfl fun c _ => Finset.sum_comm
            _ = _ := by
                rw [Finset.sum_comm (s := Finset.univ (α := Fin P → Chal))]
                exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ =>
                  Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ 1 + ∑ j : Fin P, (weight j : ℝ≥0∞) := by
        rw [hw]
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
        exact avg_cost_mult_le (fun i c => goodSet T idx ver i j c) j
          (fun i c y => goodSet_update T idx ver i j c y) (weight j)
          (fun i c => acc c (T c) = true ∧ idx i (T c) = some j)
          (fun i c hc => by simp [goodSet, goodX_centre T acc idx ver hT hc.1 hc.2])
          (fun c => (Set.ncard_le_ncard fun i hi => by
            obtain ⟨x, hx⟩ := hi
            exact ⟨x, hx.2⟩).trans (hd j c))

section

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type}
variable [DecidableEq H] [Inhabited Chal]
variable (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : (i : Fin m) → PairSlot Chal)

open Socket.FirstAccepting

/-- Only supported positions have to be charged. The original full
table, its reruns, and the postfilter are unchanged. -/
theorem limited (q : ℕ) (Q : OracleComp (ProverSpec H Chal) Out) (mult : HashMult S 1)
    (active : Fin (q+m) → Bool)
    (covered : ∀ c, ∀ z ∈ support (posRun S Q q c), ∀ i j, z.idx i = some j → active j) :
    expRuns (extract S κ q Q) ≤ 1 + ∑ j, ((active j).toNat : ℝ≥0∞) := by
  let : MeasurableSpace ((Fin (q + m) → Chal) → RunOut m q Out) := ⊤
  let raw := fun F : (Fin (q + m) → Chal) → RunOut m q Out =>
    table F (accRun S) (fun i r => r.idx i) (verRun S) (fun i => (κ i).compat)
  have heq := expectedCalls_eq_of_evalDistEq (extract_evalDistEq S κ q Q)
  rw [expRuns_eq_expectedCalls, heq, expectedCalls_bind]
  calc
    _ ≤ (∫⁻ _F, (1 + ∑ j, ((active j).toNat : ℝ≥0∞)) ∂𝒟[fixedTape.eagerTable (posRun S Q q)]) := by
      refine lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ fun F hF => ?_)
      have cap : ∀ j c,
          {i : Fin m | ∃ x, (F (Function.update c j x)).idx i = some j}.ncard ≤
            (active j).toNat := by
        intro j c
        cases e : active j with
        | true => exact eagerTablePosMult S 1 mult Q q F hF j c
        | false =>
          have empty : {i : Fin m | ∃ x, (F (Function.update c j x)).idx i = some j} = ∅ := by
            refine Set.eq_empty_of_forall_notMem ?_
            rintro i ⟨x,hx⟩
            have hm : F (Function.update c j x) ∈ support (posRun S Q q (Function.update c j x)) := by
              rw [← support_eq_of_evalDistEq (eagerTable_entry S Q q _), support_map]
              exact ⟨F,hF,rfl⟩
            exact Bool.false_ne_true (e.symm.trans (covered _ _ hm i j hx))
          rw [empty, Set.ncard_empty]
          exact Nat.zero_le _
      have hCost := weighted F (accRun S) (fun i r => r.idx i) (verRun S)
        (fun i => (κ i).compat) (accRun_hT S F) (fun j => (active j).toNat) cap
      rw [expRuns_eq_expectedCalls] at hCost
      change expectedCalls (outMap S <$> raw F) ≤ _
      have hMap := expectedCalls_map_output (fun r => r.map (algOut S)) (raw F)
      change expectedCalls (outMap S <$> raw F) = expectedCalls (raw F) at hMap
      rw [hMap]
      exact hCost
    _ = _ := by rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]

end

end DeviceBinding.SharpDate.Replay.Pivot
