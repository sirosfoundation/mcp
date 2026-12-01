-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZKT.ForgetTV

/-!
# P3.15 (S3′_T) One proof: real attempts against simulated ones

`eSimT`: the simulated attempts (the `μ`-round HVZK simulator; a returned transcript programmed,
`postT`), then the continuation `G`. **`entry_tvT`**: from a cache with `k` points, `n` real
attempts and `n` simulated ones, each followed by `G` (at most `R` queries), are within
`n·(ζ + (k + [an abort is possible]·(n·μ + R))·Σ_r β_r)`. Each attempt: real → forgetting
(`real_forget_tvT`), forgetting → simulated (the honest execution against the simulator, `ζ`), and
a simulated abort leaves the cache unchanged, so the remaining attempts start again from `σ`.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]
variable {μ : ℕ} {Stmt Wit Resp Proof : Type} {Pre : Fin μ → Type}
  (rp : RoundProver μ Stmt Wit Pre Chal Resp Proof) (hin : (r : Fin μ) → Stmt → Pre r → H)
  (s : Stmt) (w : Wit)

/-- `n` simulated attempts, then `G`. -/
noncomputable def eSimT (sim : ProbComp (Option (((r : Fin μ) → Pre r × Chal) × Resp)))
    (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) :
    ℕ → Cache H Chal → ProbComp Bool
  | 0, σ => Prod.fst <$> (simulateQ roImpl (G none)).run σ
  | n + 1, σ => (postT rp hin s σ <$> sim) >>= fun z => match z.1 with
    | some p => Prod.fst <$> (simulateQ roImpl (G (some p))).run z.2
    | none => eSimT sim G n z.2

open Classical in
/-- **One proof, real against simulated.** -/
theorem entry_tvT (sim : ProbComp (Option (((r : Fin μ) → Pre r × Chal) × Resp)))
    (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (R : ℕ)
    (hG : ∀ r, IsQueryBoundP (G r) (· matches .inr _) R)
    (hinj : Function.Injective (fun p : (r : Fin μ) × Pre r => hin p.1 s p.2))
    {ζ : ℝ≥0∞} {β : Fin μ → ℝ≥0∞}
    (hzk : letI : MeasurableSpace (Option (((r : Fin μ) → Pre r × Chal) × Resp)) := ⊤
      measureETVDist (rp.honestExecution s w) sim ≤ ζ)
    (hrp : ∀ c r x, Pr{let y ← rp.attemptAt s w c}[y.1 r = x] ≤ β r) (k : ℕ) :
    ∀ (n : ℕ) (σ : Cache H Chal), CacheSize σ k →
      letI : MeasurableSpace Bool := ⊤
      measureETVDist (eRealT rp hin s w G n σ) (eSimT rp hin s sim G n σ) ≤
        n * (ζ + ((k + if CanAbortT rp s w then n * μ + R else 0 : ℕ) : ℝ≥0∞) * ∑ r, β r) := by
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace (Option Proof × Cache H Chal) := ⊤
  let : MeasurableSpace (Option (((r : Fin μ) → Pre r × Chal) × Resp)) := ⊤
  intro n
  induction n with
  | zero =>
    intro σ _
    simp [eRealT, eSimT, RoundProver.fsRun]
  | succ n ih =>
    intro σ hσ
    have h1 := real_forget_tvT rp hin s w G n R hG hinj hrp σ k hσ
    have h2 : measureETVDist (eFT rp hin s w G n σ)
        ((postT rp hin s σ <$> sim) >>= contF rp hin s w G n) ≤ ζ := by
      refine (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans ?_
      exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans hzk
    have h3 : measureETVDist ((postT rp hin s σ <$> sim) >>= contF rp hin s w G n)
        (eSimT rp hin s sim G (n + 1) σ) ≤
        n * (ζ + ((k + if CanAbortT rp s w then n * μ + R else 0 : ℕ) : ℝ≥0∞) * ∑ r, β r) := by
      refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
        Measurable.of_discrete (fun _ => n * (ζ + ((k + if CanAbortT rp s w then n * μ + R else 0 :
          ℕ) : ℝ≥0∞) * ∑ r, β r)) (ae_evalDist_of_forall_mem_support _ fun z hz => ?_)).trans ?_
      · obtain ⟨z₁, z₂⟩ := z
        cases z₁ with
        | some p => simp [contF]
        | none =>
          have hz₂ : z₂ = σ := by
            simp only [support_map, Set.mem_image] at hz
            obtain ⟨o, -, ho⟩ := hz
            cases o with
            | none => simp [postT] at ho; exact ho.symm
            | some t => obtain ⟨tr, z⟩ := t; simp [postT] at ho
          subst hz₂
          exact ih z₂ hσ
      · rw [lintegral_const]
        exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)
    refine (measureETVDist_triangle _ (eFT rp hin s w G n σ) _).trans ?_
    refine (add_le_add h1 (measureETVDist_triangle _
      ((postT rp hin s σ <$> sim) >>= contF rp hin s w G n) _)).trans ?_
    refine (add_le_add le_rfl (add_le_add h2 h3)).trans ?_
    by_cases hA : CanAbortT rp s w
    · simp only [hA, ↓reduceIte]
      push_cast
      calc _ ≤ ((k : ℝ≥0∞) * ∑ r, β r + ((n : ℝ≥0∞) * μ + R) * ∑ r, β r +
            (ζ + n * (ζ + (k + (n * μ + R)) * ∑ r, β r))) +
            ((n : ℝ≥0∞) + 1) * μ * ∑ r, β r := le_self_add
        _ = _ := by ring
    · simp only [hA, ↓reduceIte, add_zero, zero_mul]
      push_cast
      exact le_of_eq (by ring)

end Socket
