-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9FirstAcceptingRecovery

open OracleComp OracleSpec ENNReal Rewinding MeasureTheory
namespace DeviceBinding.AcceptedTranscript.G9.Sampled
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-! # Draw an issuer before instantiating the actual registered game

The observation type, score and original verifier may depend on the draw.
Keep that observation, the draw and the run count. Loss contributions
are averaged before conditioning on any prover response. -/

structure Trial where
  Observation : Type
  extraction : ProbComp (Observation × ℕ)
  accepted : Observation → Prop
  certified : Observation → Prop
  original : ProbComp Bool
  terms : ℝ≥0∞

namespace Trial

def Bound (t : Trial) (loss cost : ℝ≥0∞) : Prop :=
  Pr{let z ← t.extraction}[t.accepted z.1] = adv t.original ∧
  Pr{let z ← t.extraction}[t.accepted z.1 ∧ ¬ t.certified z.1] ≤ loss + t.terms ∧
  expRuns t.extraction ≤ cost

variable {K : Type} (draw : ProbComp K) (tr : K → Trial)

noncomputable def average (f : K → ℝ≥0∞) : ℝ≥0∞ :=
  let : MeasurableSpace K := ⊤
  ∫⁻ k, f k ∂𝒟[draw]

noncomputable def joint : ProbComp ((Σ k, (tr k).Observation) × ℕ) := do
  let k ← draw
  (fun r => (⟨k,r.1⟩,r.2)) <$> (tr k).extraction

theorem scored (score : ∀ k, (tr k).Observation → Prop) :
    Pr{let r ← joint draw tr}[score r.1.1 r.1.2] =
      average draw (fun k => Pr{let z ← (tr k).extraction}[score k z.1]) := by
  let : MeasurableSpace K := ⊤
  unfold joint average
  rw [prEvent_bind_eq_lintegral_of_discrete]
  simp only [prEvent_map]

theorem combine (loss cost : ℝ≥0∞) (pointwise : ∀ k, (tr k).Bound loss cost) :
    (∀ obs : K → Prop,
      Pr{let r ← joint draw tr}[obs r.1.1 ∧ (tr r.1.1).accepted r.1.2] =
        Pr{let r ← (draw >>= fun k => Prod.mk k <$> (tr k).original)}[obs r.1 ∧ r.2 = true]) ∧
    Pr{let r ← joint draw tr}[(tr r.1.1).accepted r.1.2 ∧ ¬ (tr r.1.1).certified r.1.2] ≤
      loss + average draw (fun k => (tr k).terms) ∧
    expRuns (joint draw tr) ≤ cost := by
  let : MeasurableSpace K := ⊤
  refine ⟨fun obs => ?_,?_,?_⟩
  · rw [scored draw tr (fun k x => obs k ∧ (tr k).accepted x)]
    unfold average
    rw [prEvent_bind_eq_lintegral_of_discrete]
    apply lintegral_congr
    intro k
    rw [prEvent_map]
    by_cases h : obs k
    · simpa only [h,true_and,adv] using (pointwise k).1
    · simp [h]
  · rw [scored draw tr (fun k x => (tr k).accepted x ∧ ¬ (tr k).certified x)]
    unfold average
    refine (lintegral_mono fun k => (pointwise k).2.1).trans ?_
    rw [lintegral_add_left measurable_const,lintegral_const]
    exact add_le_add (mul_le_of_le_one_right' (evalDist_apply_univ_le_one draw)) le_rfl
  · rw [joint,expRuns_eq_expectedCalls,expectedCalls_bind]
    refine le_trans (b := ∫⁻ _ : K, cost ∂𝒟[draw]) (lintegral_mono fun k => ?_) ?_
    · rw [expectedCalls_map_output (fun x : (tr k).Observation => (⟨k,x⟩ : Σ j, (tr j).Observation)) (tr k).extraction,← expRuns_eq_expectedCalls]
      exact (pointwise k).2.2
    · rw [lintegral_const]
      exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one draw)

end Trial
end DeviceBinding.AcceptedTranscript.G9.Sampled
