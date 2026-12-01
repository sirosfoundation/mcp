-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZK.Entry

/-!
# P2.13 (S3′) One proof: real attempts against simulated ones

`eSim`: the simulated attempts (the HVZK simulator; the oracle programmed at the hash input of a
returned transcript, `postA`), then the continuation `G`. **`entry_tv`**: from a cache with `k`
points, `n` real attempts and `n` simulated ones, each followed by `G`, are within
`n·(ζ + (k + [an abort is possible]·(n + R))·β)`. Each attempt: real → forgetting
(`real_forget_tv`), forgetting → simulated (the honest execution against the simulator, `ζ`), and a
simulated abort leaves the cache unchanged, so the remaining attempts start again from `σ`.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]
variable {Stmt Wit Commit St Resp Proof : Type} {relB : Stmt → Wit → Bool}
  (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB) (hashIn : Stmt → Commit → H)
  (s : Stmt) (w : Wit)

/-- `n` simulated attempts, then `G`. -/
noncomputable def eSim (sim : ProbComp (Option (Commit × Chal × Resp)))
    (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) :
    ℕ → Cache H Chal → ProbComp Bool
  | 0, σ => Prod.fst <$> (simulateQ roImpl (G none)).run σ
  | n + 1, σ => (postA ep hashIn s σ <$> sim) >>= fun z => match z.1 with
    | some p => Prod.fst <$> (simulateQ roImpl (G (some p))).run z.2
    | none => eSim sim G n z.2

open Classical in
/-- **One proof, real against simulated.** -/
theorem entry_tv (sim : ProbComp (Option (Commit × Chal × Resp)))
    (G : Option Proof → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (R : ℕ)
    (hG : ∀ r, IsQueryBoundP (G r) (· matches .inr _) R) (hinj : Function.Injective (hashIn s))
    {ζ β : ℝ≥0∞}
    (hzk : letI : MeasurableSpace (Option (Commit × Chal × Resp)) := ⊤
      measureETVDist (ep.ids.honestExecution s w) sim ≤ ζ)
    (hcp : ∀ a₀, Pr{let x ← ep.ids.commit s w}[x.1 = a₀] ≤ β) (k : ℕ) :
    ∀ (n : ℕ) (σ : Cache H Chal), CacheSize σ k →
      letI : MeasurableSpace Bool := ⊤
      measureETVDist (eReal ep hashIn s w G n σ) (eSim ep hashIn s sim G n σ) ≤
        n * (ζ + ((k + if CanAbort ep s w then n + R else 0 : ℕ) : ℝ≥0∞) * β) := by
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace (Option Proof × Cache H Chal) := ⊤
  let : MeasurableSpace (Option (Commit × Chal × Resp)) := ⊤
  intro n
  induction n with
  | zero =>
    intro σ _
    simp [eReal, eSim, EntryProver.fsRun]
  | succ n ih =>
    intro σ hσ
    let K : (Option Proof × Cache H Chal) → ProbComp Bool := fun z => match z.1 with
      | some p => Prod.fst <$> (simulateQ roImpl (G (some p))).run z.2
      | none => eReal ep hashIn s w G n z.2
    have h1 := real_forget_tv ep hashIn s w G n R hG hinj hcp σ k hσ
    have h2 : measureETVDist (eF ep hashIn s w G n σ)
        ((postA ep hashIn s σ <$> sim) >>= K) ≤ ζ := by
      refine (measureETVDist_bind_le _ _ K Measurable.of_discrete).trans ?_
      exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans hzk
    have h3 : measureETVDist ((postA ep hashIn s σ <$> sim) >>= K)
        (eSim ep hashIn s sim G (n + 1) σ) ≤
        n * (ζ + ((k + if CanAbort ep s w then n + R else 0 : ℕ) : ℝ≥0∞) * β) := by
      refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
        Measurable.of_discrete (fun _ => n * (ζ + ((k + if CanAbort ep s w then n + R else 0 :
          ℕ) : ℝ≥0∞) * β)) (ae_evalDist_of_forall_mem_support _ fun z hz => ?_)).trans ?_
      · obtain ⟨z₁, z₂⟩ := z
        cases z₁ with
        | some p => simp [K]
        | none =>
          have hz₂ : z₂ = σ := by
            simp only [support_map, Set.mem_image] at hz
            obtain ⟨o, -, ho⟩ := hz
            cases o with
            | none => simp [postA] at ho; exact ho.symm
            | some t => obtain ⟨a, c, r⟩ := t; simp [postA] at ho
          subst hz₂
          exact ih z₂ hσ
      · rw [lintegral_const]
        exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)
    refine (measureETVDist_triangle _ (eF ep hashIn s w G n σ) _).trans ?_
    refine (add_le_add h1 (measureETVDist_triangle _ ((postA ep hashIn s σ <$> sim) >>= K)
      _)).trans ?_
    refine (add_le_add le_rfl (add_le_add h2 h3)).trans ?_
    by_cases hA : CanAbort ep s w
    · simp only [hA, ↓reduceIte]
      push_cast
      calc _ ≤ ((k : ℝ≥0∞) * β + ((n : ℝ≥0∞) + R) * β + (ζ + n * (ζ + (k + (n + R)) * β))) +
            ((n : ℝ≥0∞) + 1) * β := le_self_add
        _ = _ := by ring
    · simp only [hA, ↓reduceIte, add_zero, zero_mul]
      push_cast
      exact le_of_eq (by ring)

end Socket
