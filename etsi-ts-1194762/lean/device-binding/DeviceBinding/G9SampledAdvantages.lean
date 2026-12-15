-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9SampledLaw

open OracleComp OracleSpec ENNReal Rewinding MeasureTheory
namespace DeviceBinding.AcceptedTranscript.G9.Sampled
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-! # Sampled issuer games and averages of fixed-key scores

The challenger supplies the public key to a single public algorithm.
Neither the signing state nor the choice of a conditioned key is
passed into that algorithm. -/

namespace Trial

variable {K : Type} (draw : ProbComp K)

theorem average_add (f g : K → ℝ≥0∞) :
    average draw (fun k => f k + g k) = average draw f + average draw g := by
  let : MeasurableSpace K := ⊤
  exact lintegral_add_left Measurable.of_discrete _

theorem average_sum {n : ℕ} (f : Fin n → K → ℝ≥0∞) :
    average draw (fun k => ∑ i, f i k) = ∑ i, average draw (f i) := by
  let : MeasurableSpace K := ⊤
  exact lintegral_finsetSum _ (fun i _ => Measurable.of_discrete)

theorem average_adv (E : K → ProbComp Bool) :
    average draw (fun k => adv (E k)) = adv (draw >>= E) := by
  let : MeasurableSpace K := ⊤
  unfold average adv
  rw [prEvent_bind_eq_lintegral_of_discrete]

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L : ℕ} (I : Issuer F G L)

def fixed (k : I.K) : Issuer F G L := { I with keyGen := pure k }

theorem sampled_forge (sg : SigGens G L)
    (R : I.PK → OracleComp (unifSpec + SignSpec F G L) ((Fin L → F) × G × F)) :
    average I.keyGen (fun k => adv (forgeExp (fixed I k) sg R)) = adv (forgeExp I sg R) := by
  rw [average_adv]
  unfold forgeExp fixed
  simp only [pure_bind]
  rfl

omit [Field F] [AddCommGroup G] [Module F G] in
theorem sampled_key [DecidableEq F] (R : I.PK → OracleComp (unifSpec + SignSpec F G L) F) :
    average I.keyGen (fun k => adv (keyExp (fixed I k) R)) = adv (keyExp I R) := by
  rw [average_adv]
  unfold keyExp fixed
  simp only [pure_bind]
  rfl

end Trial
end DeviceBinding.AcceptedTranscript.G9.Sampled
