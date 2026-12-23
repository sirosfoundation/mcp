import CredProofs.Paper.Generic.Recovery

/-! App. D.C. Coordinate sums, sampling pools and call counters. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Star

/-- `expRuns` is VCV-io's expected counter `expectedCalls`. -/
theorem expRuns_eq_expectedCalls {β : Type} (mx : ProbComp (β × ℕ)) :
    expRuns mx = expectedCalls mx := by
  rw [expRuns, expectedCalls_eq_lintegral_counter, lintegral_countable']
  refine tsum_congr fun n => ?_
  rw [prEvent_eq_evalDist_singleton, mul_comm]

theorem coins_run {β : Type} (oa : ProbComp β) (s : ℕ) :
    (simulateQ (coins (S := ℕ)) oa).run s = (·, s) <$> oa := by
  simp [coins, simulateQ_liftTarget]
end Star
open ENNReal

namespace Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] {P : ℕ}

omit [DecidableEq Chal] in
/-- **Resampling a coordinate.** -/
theorem sum_sum_update (j : Fin P) (f : (Fin P → Chal) → ℝ≥0∞) :
    ∑ c, ∑ x, f (Function.update c j x) = Fintype.card Chal * ∑ c, f c := by
  let Φ : (Fin P → Chal) × Chal → (Fin P → Chal) × Chal :=
    fun p => (Function.update p.1 j p.2, p.1 j)
  have hΦ : Function.Involutive Φ := by
    rintro ⟨c, x⟩
    simp [Φ]
  calc ∑ c, ∑ x, f (Function.update c j x) = ∑ p : (Fin P → Chal) × Chal, f (Φ p).1 := by
        rw [Fintype.sum_prod_type]
    _ = ∑ p : (Fin P → Chal) × Chal, f p.1 :=
        Equiv.sum_comp (Function.Involutive.toPerm Φ hΦ) (fun p : (Fin P → Chal) × Chal => f p.1)
    _ = ∑ c, ∑ _x : Chal, f c := by rw [Fintype.sum_prod_type]
    _ = Fintype.card Chal * ∑ c, f c := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

end Star
open OracleComp OracleSpec Rewinding ENNReal

namespace Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] {P m' : ℕ} {α : Type}
theorem mem_pool {x x₀ : Chal} : x ∈ pool x₀ ↔ x ≠ x₀ := by
  simp [pool]

theorem countP_pool (f : Chal → Bool) (x₀ : Chal) :
    (pool x₀).countP f = ((Finset.univ.erase x₀).filter fun x => f x = true).card := by
  have h : (pool x₀).countP f = (pool x₀).countP (fun a => decide (f a = true)) := by simp
  rw [h, pool, ← Multiset.coe_countP, Finset.coe_toList, Multiset.countP_eq_card_filter]
  rfl
end Star
open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] {P m' : ℕ}
  {α : Type} (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
  (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)
omit [DecidableEq Chal] in
/-- The acceptance probability of a uniform centre, as an average. -/
theorem prEvent_acc_eq :
    Pr{let c ← $ᵗ (Fin P → Chal)}[acc c (T c) = true] =
      ∑ c, (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹ * (if acc c (T c) = true then 1 else 0) := by
  have h := prEvent_bind_eq_sum_fintype ($ᵗ (Fin P → Chal))
    (fun c => (pure c : ProbComp (Fin P → Chal))) (fun c => acc c (T c) = true)
  rw [bind_pure] at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton, map_pure, prEvent_pure_prop]
end Star

end CredProofs.Model.Trees
