-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZK.EntryTV

/-!
# P2.14 (S3′) The proofs of one presentation, real against simulated, with a continuation

**`tv_seq_cont`**: the real provers in order (each with at most `wq i` oracle queries) and the
simulated ones (each adding at most `wq i` cached points), both followed by a continuation `G`
against the lazily sampled oracle, are within `Σ_i c_i` when each proof, followed by any
continuation, is within `c_i` from every state whose points, the proof's `wq i` and the
continuation's queries fit in `K`. The hybrid replaces the first proof, then the rest.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

omit [DecidableEq H] [SampleableType Chal] in
theorem isQueryBoundP_seqDep : ∀ {n : ℕ} {β : Fin n → Type}
    (g : (i : Fin n) → OracleComp (unifSpec + (H →ₒ Chal)) (β i)) (wq : Fin n → ℕ),
    (∀ i, IsQueryBoundP (g i) (· matches .inr _) (wq i)) →
    IsQueryBoundP (seqDep g) (· matches .inr _) (∑ i, wq i)
  | 0, _, _, _, _ => by simp [seqDep]
  | n + 1, β, g, wq, hg => by
      simp only [seqDep]
      rw [Fin.sum_univ_succ]
      refine isQueryBoundP_bind (hg 0) fun a _ => ?_
      rw [← add_zero (∑ i : Fin n, wq i.succ)]
      exact isQueryBoundP_bind (isQueryBoundP_seqDep (β := fun i => β i.succ)
        (fun i => g i.succ) (fun i => wq i.succ) fun i => hg i.succ) fun _ _ => by simp

/-- **The proofs of a presentation with a continuation.** -/
theorem tv_seq_cont (K : ℕ) : ∀ {n : ℕ} {β : Fin n → Type}
    (g : (i : Fin n) → OracleComp (unifSpec + (H →ₒ Chal)) (β i))
    (h : (i : Fin n) → StateT (Cache H Chal) ProbComp (β i)) (wq : Fin n → ℕ)
    (c : Fin n → ℝ≥0∞),
    (∀ i, IsQueryBoundP (g i) (· matches .inr _) (wq i)) →
    (∀ i σ k, CacheSize σ k → ∀ z ∈ support ((h i).run σ), CacheSize z.2 (k + wq i)) →
    (∀ i (G : β i → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (R : ℕ) σ k,
      (∀ a, IsQueryBoundP (G a) (· matches .inr _) R) → CacheSize σ k → k + wq i + R ≤ K →
      letI : MeasurableSpace Bool := ⊤
      measureETVDist (Prod.fst <$> (simulateQ roImpl (g i >>= G)).run σ)
        ((h i).run σ >>= fun z => Prod.fst <$> (simulateQ roImpl (G z.1)).run z.2) ≤ c i) →
    ∀ (G : ((i : Fin n) → β i) → OracleComp (unifSpec + (H →ₒ Chal)) Bool) (R : ℕ)
      (σ : Cache H Chal) (k : ℕ), (∀ r, IsQueryBoundP (G r) (· matches .inr _) R) →
      CacheSize σ k → k + ∑ i, wq i + R ≤ K →
      letI : MeasurableSpace Bool := ⊤
      measureETVDist (Prod.fst <$> (simulateQ roImpl (seqDep g >>= G)).run σ)
        ((seqDep h).run σ >>= fun z => Prod.fst <$> (simulateQ roImpl (G z.1)).run z.2) ≤
        ∑ i, c i
  | 0, β, g, h, wq, c, _, _, _, G, R, σ, k, _, _, _ => by
      let : MeasurableSpace Bool := ⊤
      simp [seqDep]
  | n + 1, β, g, h, wq, c, hg, hh, hstep, G, R, σ, k, hG, hσ, hK => by
      let : MeasurableSpace Bool := ⊤
      let : MeasurableSpace (β 0 × Cache H Chal) := ⊤
      rw [Fin.sum_univ_succ] at hK ⊢
      let G₀ : β 0 → OracleComp (unifSpec + (H →ₒ Chal)) Bool := fun a =>
        seqDep (β := fun i => β i.succ) (fun i => g i.succ) >>= fun rest => G (Fin.cons a rest)
      have hG₀ : ∀ a, IsQueryBoundP (G₀ a) (· matches .inr _) (∑ i : Fin n, wq i.succ + R) :=
        fun a => isQueryBoundP_bind (isQueryBoundP_seqDep (β := fun i => β i.succ)
          (fun i => g i.succ) (fun i => wq i.succ) fun i => hg i.succ) fun _ _ => hG _
      have e₁ : (seqDep g >>= G) = g 0 >>= G₀ := by
        simp only [seqDep, bind_assoc, pure_bind, G₀]
      have e₂ : ((seqDep h).run σ >>= fun z => Prod.fst <$> (simulateQ roImpl (G z.1)).run z.2) =
          (h 0).run σ >>= fun z => (seqDep (β := fun i => β i.succ) (fun i => h i.succ)).run z.2
            >>= fun w => Prod.fst <$> (simulateQ roImpl (G (Fin.cons z.1 w.1))).run w.2 := by
        simp only [seqDep, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
      rw [e₁, e₂]
      refine (measureETVDist_triangle _ ((h 0).run σ >>= fun z =>
        Prod.fst <$> (simulateQ roImpl (G₀ z.1)).run z.2) _).trans (add_le_add
          (hstep 0 G₀ _ σ k hG₀ hσ (by omega)) ?_)
      refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
        Measurable.of_discrete (fun _ => ∑ i : Fin n, c i.succ)
        (ae_evalDist_of_forall_mem_support _ fun z hz => ?_)).trans ?_
      · exact tv_seq_cont K (β := fun i => β i.succ) (fun i => g i.succ) (fun i => h i.succ)
          (fun i => wq i.succ) (fun i => c i.succ) (fun i => hg i.succ)
          (fun i => hh i.succ) (fun i => hstep i.succ) (fun rest => G (Fin.cons z.1 rest)) R z.2
          (k + wq 0) (fun _ => hG _) (hh 0 σ k hσ z hz) (by omega)
      · rw [lintegral_const]
        exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

end Socket
