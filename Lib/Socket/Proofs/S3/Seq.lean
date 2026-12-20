-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.S1
import Socket.Proofs.Priv.Stat

/-!
# P2.1 (S3) The provers of a presentation in sequence

`tv_seqDep`: two sequences of computations, run in order against the lazily sampled oracle, are
within `Σ_i ε_i` when step `i` is within `ε_i` from every good state that the second sequence's
prefixes reach (`PrefGood`). This is the hybrid over the proofs of one presentation: the first
`i` proofs with the second witnesses, the rest with the first.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

/-- The states the prefixes of `g` reach from `σ` are good. -/
def PrefGood (Good : Cache H Chal → Prop) : ∀ {n : ℕ} {β : Fin n → Type},
    ((i : Fin n) → OracleComp (unifSpec + (H →ₒ Chal)) (β i)) → Cache H Chal → Prop
  | 0, _, _, σ => Good σ
  | _ + 1, β, g, σ => Good σ ∧ ∀ z ∈ support ((simulateQ roImpl (g 0)).run σ),
      PrefGood Good (β := fun i => β i.succ) (fun i => g i.succ) z.2

theorem prefGood_self (Good : Cache H Chal → Prop) : ∀ {n : ℕ} {β : Fin n → Type}
    (g : (i : Fin n) → OracleComp (unifSpec + (H →ₒ Chal)) (β i)) (σ : Cache H Chal),
    PrefGood Good g σ → Good σ
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, h => h.1

/-- **The hybrid over a sequence.** -/
theorem tv_seqDep (Good : Cache H Chal → Prop) : ∀ {n : ℕ} {β : Fin n → Type}
    (g₁ g₂ : (i : Fin n) → OracleComp (unifSpec + (H →ₒ Chal)) (β i)) (ε : Fin n → ℝ≥0∞),
    (∀ i σ, Good σ →
      letI : MeasurableSpace (β i × Cache H Chal) := ⊤
      measureETVDist ((simulateQ roImpl (g₁ i)).run σ) ((simulateQ roImpl (g₂ i)).run σ) ≤
        ε i) →
    ∀ σ, PrefGood Good g₂ σ →
      letI : MeasurableSpace (((i : Fin n) → β i) × Cache H Chal) := ⊤
      measureETVDist ((simulateQ roImpl (seqDep g₁)).run σ)
        ((simulateQ roImpl (seqDep g₂)).run σ) ≤ ∑ i, ε i
  | 0, β, g₁, g₂, ε, _, σ, _ => by simp [seqDep]
  | n + 1, β, g₁, g₂, ε, hstep, σ, hg => by
      let : MeasurableSpace (((i : Fin (n + 1)) → β i) × Cache H Chal) := ⊤
      let : MeasurableSpace (β 0 × Cache H Chal) := ⊤
      let : MeasurableSpace (((i : Fin n) → β i.succ) × Cache H Chal) := ⊤
      simp only [seqDep, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
      rw [Fin.sum_univ_succ]
      refine (measureETVDist_bind_bind_le_add_lintegral _ _ _ _ Measurable.of_discrete
        Measurable.of_discrete (fun _ => ∑ i : Fin n, ε i.succ)
        (ae_evalDist_of_forall_mem_support _ fun z hz => ?_)).trans ?_
      · have ih := tv_seqDep Good (β := fun i => β i.succ) (fun i => g₁ i.succ)
          (fun i => g₂ i.succ) (fun i => ε i.succ) (fun i σ hσ => hstep i.succ σ hσ) z.2
          (hg.2 z hz)
        refine le_trans ?_ ih
        simp only [bind_pure_comp]
        exact measureETVDist_map_le _ _ _ Measurable.of_discrete
      · refine add_le_add (hstep 0 σ hg.1) ?_
        rw [lintegral_const]
        exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

end Socket
