-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmHonestRecovery
import Socket.Credential.AdaptiveSession

/-! # Average a joint recovery experiment over the honest tape

Retain every run, even if the original did not pass. Both experiments
use the same input tape law. The first allowance is the probability
that the ordinary run fails, including any early stop. -/

namespace DeviceBinding.PSDatePm.Config
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal MeasureTheory
open Socket.Credential.Session (average)
set_option maxHeartbeats 1500000

theorem mixRetained {T A R : Type} (tapes : ProbComp T) (honest : T → ProbComp A)
    (extract : T → ProbComp R) (out : R → A)
    (ok : A → Prop) (explained : R → Prop) (a b : ℝ≥0∞) (loss : T → ℝ≥0∞)
    (margin : ∀ t, out <$> extract t =ᵈ honest t)
    (fail : ∀ t, Pr{let z ← extract t}[ok (out z) ∧ ¬ explained z] ≤ b + loss t)
    (complete : Pr{let z ← tapes >>= honest}[¬ ok z] ≤ a) :
    (out <$> (tapes >>= extract) =ᵈ tapes >>= honest) ∧
    Pr{let z ← tapes >>= extract}[¬ (ok (out z) ∧ explained z)] ≤ a + b + average tapes loss := by
  have law : out <$> (tapes >>= extract) =ᵈ tapes >>= honest := by
    rw [map_bind]
    exact EvalDistEq.bind_right tapes margin
  refine ⟨law,?_⟩
  rw [← law.prEvent_eq,prEvent_map] at complete
  rw [add_assoc]
  refine (prEvent_mono _ _ (fun z => ¬ ok (out z) ∨ (ok (out z) ∧ ¬ explained z))
    (fun z hz => by tauto)).trans ((prEvent_or_le _ _ _).trans (add_le_add complete ?_))
  let : MeasurableSpace T := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete]
  refine (lintegral_mono (μ := 𝒟[tapes]) fail).trans ?_
  rw [lintegral_add_left Measurable.of_discrete]
  unfold Socket.Credential.Session.average
  simp

end DeviceBinding.PSDatePm.Config
