-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Table.Round

/-!
# 3.3 The rounds in sequence

`untilFail rounds` runs the rounds in order and stops at the first failure. Against a table with
VCV-io's counter:
* `untilFail_sound`: every returned result is a result of its own round;
* `untilFail_isSome`: when each round's success is determined, the sequence succeeds exactly when
  every round does;
* `expectedCalls_untilFail_le`: the expected count is at most the sum of the rounds' expected
  counts (each round's count does not depend on its starting counter, `Rewinding.counted_run_add`).
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Star

variable {Q α β : Type} (T : Q → α)

/-- `untilFail` unfolded one step. -/
theorem untilFail_succ {n : ℕ} (rounds : Fin (n + 1) → OracleComp (unifSpec + rerunSpec Q α)
    (Option β)) :
    untilFail rounds = rounds 0 >>= fun r => match r with
      | none => pure none
      | some a => Option.map (fun rest => Fin.cons a rest) <$> untilFail fun i => rounds i.succ :=
  rfl

/-- The run of `untilFail` unfolded one step. -/
theorem run_untilFail_succ {n : ℕ}
    (rounds : Fin (n + 1) → OracleComp (unifSpec + rerunSpec Q α) (Option β)) (s : ℕ) :
    (simulateQ (coins (S := ℕ) + counted T) (untilFail rounds)).run s =
      (simulateQ (coins (S := ℕ) + counted T) (rounds 0)).run s >>= fun z => match z.1 with
        | none => pure (none, z.2)
        | some a => (fun y => (y.1.map (fun rest => Fin.cons a rest), y.2)) <$>
            (simulateQ (coins (S := ℕ) + counted T) (untilFail fun i => rounds i.succ)).run z.2 := by
  rw [untilFail_succ, simulateQ_bind, StateT.run_bind]
  refine bind_congr fun z => ?_
  rcases z with ⟨_ | a, k⟩
  · simp
  · simp [simulateQ_map, StateT.run_map]

theorem untilFail_sound : ∀ {n : ℕ}
    (rounds : Fin n → OracleComp (unifSpec + rerunSpec Q α) (Option β)) (s : ℕ)
    {z : Option (Fin n → β) × ℕ},
    z ∈ support ((simulateQ (coins (S := ℕ) + counted T) (untilFail rounds)).run s) →
    ∀ rs, z.1 = some rs → ∀ i, ∃ s₁, ∃ z₁ ∈ support
      ((simulateQ (coins (S := ℕ) + counted T) (rounds i)).run s₁), z₁.1 = some (rs i)
  | 0, _, _, _, _, _, _, i => i.elim0
  | n + 1, rounds, s, z, hz, rs, hrs, i => by
      rw [run_untilFail_succ, mem_support_bind_iff] at hz
      obtain ⟨z₀, hz₀, hz⟩ := hz
      rcases hz₀' : z₀ with ⟨_ | a, k⟩
      · rw [hz₀'] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        rw [hz] at hrs; cases hrs
      · rw [hz₀'] at hz hz₀
        simp only [support_map, Set.mem_image] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        cases hy1 : y.1 with
        | none => rw [hy1] at hrs; cases hrs
        | some rest =>
            rw [hy1] at hrs
            simp only [Option.map_some, Option.some.injEq] at hrs
            subst hrs
            refine Fin.cases ⟨s, _, hz₀, by simp⟩ (fun i => ?_) i
            obtain ⟨s₁, z₁, hz₁, h⟩ := untilFail_sound (fun i => rounds i.succ) k hy rest hy1 i
            exact ⟨s₁, z₁, hz₁, by simpa using h⟩

theorem untilFail_isSome : ∀ {n : ℕ}
    (rounds : Fin n → OracleComp (unifSpec + rerunSpec Q α) (Option β)) (q : Fin n → Bool),
    (∀ i s, ∀ z ∈ support ((simulateQ (coins (S := ℕ) + counted T) (rounds i)).run s),
      z.1.isSome = q i) →
    ∀ s, ∀ z ∈ support ((simulateQ (coins (S := ℕ) + counted T) (untilFail rounds)).run s),
      z.1.isSome = decide (∀ i, q i = true)
  | 0, _, _, _, s, z, hz => by
      simp only [untilFail, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz; simp
  | n + 1, rounds, q, hq, s, z, hz => by
      rw [run_untilFail_succ, mem_support_bind_iff] at hz
      obtain ⟨z₀, hz₀, hz⟩ := hz
      have h0 := hq 0 s z₀ hz₀
      rcases z₀ with ⟨_ | a, k⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp only [Option.isSome_none] at h0
        simp only [Option.isSome_none, Bool.false_eq, decide_eq_false_iff_not, not_forall]
        exact ⟨0, by rw [← h0]; simp⟩
      · simp only [support_map, Set.mem_image] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        have ih := untilFail_isSome (fun i => rounds i.succ) (fun i => q i.succ)
          (fun i => hq i.succ) k y hy
        simp only [Option.isSome_some] at h0
        simp only [Option.isSome_map, ih, Fin.forall_fin_succ, ← h0, true_and]

/-- Shifting the counter by `k` adds `k` to its expectation. -/
theorem expectedCalls_shift {γ : Type} (X : ProbComp (γ × ℕ)) (k : ℕ) :
    expectedCalls ((fun z => (z.1, z.2 + k)) <$> X) = expectedCalls X + k := by
  rw [expectedCalls_eq_lintegral_counter, expectedCalls_eq_lintegral_counter]
  have h : Prod.snd <$> ((fun z => (z.1, z.2 + k)) <$> X) =
      (fun n => n + k) <$> (Prod.snd <$> X) := by
    simp [Functor.map_map]
  rw [h, lintegral_evalDist_map_of_discrete]
  simp only [Nat.cast_add]
  rw [lintegral_add_right _ measurable_const, lintegral_const, evalDist_apply_univ_eq_one, mul_one]

/-- A continuation whose expected count is at most its starting counter plus `E` adds at most `E`
to the expected count. -/
theorem expectedCalls_bind_le {γ δ : Type} (mx : ProbComp (γ × ℕ))
    (g : γ × ℕ → ProbComp (δ × ℕ)) (E : ℝ≥0∞) (hg : ∀ z, expectedCalls (g z) ≤ z.2 + E) :
    expectedCalls (mx >>= g) ≤ expectedCalls mx + E := by
  let : MeasurableSpace (γ × ℕ) := ⊤
  rw [expectedCalls_bind]
  calc ∫⁻ z, expectedCalls (g z) ∂𝒟[mx] ≤ ∫⁻ z, ((z.2 : ℝ≥0∞) + E) ∂𝒟[mx] := lintegral_mono hg
    _ = ∫⁻ z, (z.2 : ℝ≥0∞) ∂𝒟[mx] + E := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, evalDist_apply_univ_eq_one,
          mul_one]
    _ = expectedCalls mx + E := by
        rw [expectedCalls_eq_lintegral_counter, lintegral_evalDist_map_of_discrete]

theorem expectedCalls_untilFail_le : ∀ {n : ℕ}
    (rounds : Fin n → OracleComp (unifSpec + rerunSpec Q α) (Option β)),
    expectedCalls ((simulateQ (coins (S := ℕ) + counted T) (untilFail rounds)).run 0) ≤
      ∑ i, expectedCalls ((simulateQ (coins (S := ℕ) + counted T) (rounds i)).run 0)
  | 0, _ => by simp [untilFail]
  | n + 1, rounds => by
      rw [run_untilFail_succ, Fin.sum_univ_succ]
      refine (expectedCalls_bind_le _ _ _ fun z => ?_).trans
        (add_le_add le_rfl (expectedCalls_untilFail_le fun i => rounds i.succ))
      rcases z with ⟨_ | a, k⟩
      · simp
      · have h := expectedCalls_map_output
          (fun y : Option (Fin n → β) => y.map fun rest => (Fin.cons a rest : Fin (n + 1) → β))
          ((simulateQ (coins (S := ℕ) + counted T) (untilFail fun i => rounds i.succ)).run k)
        beta_reduce at h
        simp only
        rw [h, ← Nat.zero_add k, counted_run_add T _ 0 k, expectedCalls_shift, add_comm]
        simp

end Star
