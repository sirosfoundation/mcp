-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9SampledAdvantages

/-! Average a family of fixed-key experiments. The tag is for the
challenger's scoring only. The original observation and run count
remain available without conditioning on a successful issue or show. -/
namespace DeviceBinding.IssuerDraw
open OracleComp OracleSpec ENNReal Rewinding MeasureTheory Star Socket
open AcceptedTranscript.G9.Sampled
variable {K : Type} {O W : K → Type} (d : ProbComp K)

noncomputable def observed (g : ∀ k, ProbComp (O k)) : ProbComp (Σ k, O k) :=
  d >>= fun k => Sigma.mk k <$> g k

noncomputable def retained (f : ∀ k, ProbComp (W k × ℕ)) : ProbComp ((Σ k, W k) × ℕ) :=
  d >>= fun k => (fun r => (⟨k,r.1⟩,r.2)) <$> f k

theorem original (f : ∀ k, ProbComp (W k × ℕ)) (g : ∀ k, ProbComp (O k)) (π : ∀ k, W k → O k)
    (law : ∀ k, (fun r => π k r.1) <$> f k =ᵈ g k) :
    (fun r => (⟨r.1.1,π r.1.1 r.1.2⟩ : Σ k, O k)) <$> retained d f =ᵈ observed d g := by
  rw [retained,observed,map_bind]
  refine EvalDistEq.bind_right _ fun k => ?_
  simpa only [Functor.map_map,Function.comp_def] using EvalDistEq.map (law k) (Sigma.mk k)

theorem scored (g : ∀ k, ProbComp (O k)) (B : ∀ k, O k → Prop) :
    Pr{let z ← observed d g}[B z.1 z.2] =
      Trial.average d (fun k => Pr{let z ← g k}[B k z]) := by
  let : MeasurableSpace K := ⊤
  unfold observed Trial.average
  rw [prEvent_bind_eq_lintegral_of_discrete]
  simp only [prEvent_map]

theorem observed_le (g : ∀ k, ProbComp (O k)) (B : ∀ k, O k → Prop) (b : K → ℝ≥0∞)
    (per : ∀ k, Pr{let z ← g k}[B k z] ≤ b k) :
    Pr{let z ← observed d g}[B z.1 z.2] ≤ Trial.average d b := by
  let : MeasurableSpace K := ⊤
  rw [scored]
  exact lintegral_mono per

theorem retained_le (f : ∀ k, ProbComp (W k × ℕ)) (B : ∀ k, W k → Prop) (b : K → ℝ≥0∞)
    (per : ∀ k, Pr{let z ← f k}[B k z.1] ≤ b k) :
    Pr{let z ← retained d f}[B z.1.1 z.1.2] ≤ Trial.average d b := by
  let : MeasurableSpace K := ⊤
  unfold retained Trial.average
  rw [prEvent_bind_eq_lintegral_of_discrete]
  simp only [prEvent_map]
  exact lintegral_mono per

theorem runs (f : ∀ k, ProbComp (W k × ℕ)) (cost : ℝ≥0∞)
    (per : ∀ k, expRuns (f k) ≤ cost) : expRuns (retained d f) ≤ cost := by
  let : MeasurableSpace K := ⊤
  rw [retained,expRuns_eq_expectedCalls,expectedCalls_bind]
  refine le_trans (b := ∫⁻ _ : K, cost ∂𝒟[d]) (lintegral_mono fun k => ?_) ?_
  · rw [expectedCalls_map_output (Sigma.mk (β := W) k) (f k), ← expRuns_eq_expectedCalls]
    exact per k
  · rw [lintegral_const]
    exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one d)

theorem average_const_le (b : ℝ≥0∞) : Trial.average d (fun _ => b) ≤ b := by
  let : MeasurableSpace K := ⊤
  unfold Trial.average
  rw [lintegral_const]
  exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one d)

theorem average_mono {f g : K → ℝ≥0∞} (h : ∀ k, f k ≤ g k) :
    Trial.average d f ≤ Trial.average d g := by
  let : MeasurableSpace K := ⊤
  exact lintegral_mono h

end DeviceBinding.IssuerDraw
