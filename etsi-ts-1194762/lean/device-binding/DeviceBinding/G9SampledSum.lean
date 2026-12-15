-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9SampledAdvantages

open OracleComp OracleSpec ENNReal Rewinding MeasureTheory
namespace DeviceBinding.AcceptedTranscript.G9.Sampled
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-! # Decomposition into ordinary issuer challengers and sampled local trials

The first two clients are fixed before the challenger draws its key.
The three other reduction families run their own independent setup.
Only the sum of their marginal probabilities is used. -/

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] {L : ℕ}
    (I : Issuer F G L) (sg : SigGens G L)
    (forge : I.PK → OracleComp (unifSpec + SignSpec F G L) ((Fin L → F) × G × F))
    (report : I.PK → OracleComp (unifSpec + SignSpec F G L) F)
    (relation collision : I.K → ProbComp Bool)
    {P : ℕ} (plugin : Fin P → I.K → ProbComp Bool)

noncomputable def sumGames : ℝ≥0∞ :=
  adv (forgeExp I sg forge) + adv (keyExp I report) +
  adv (I.keyGen >>= relation) + adv (I.keyGen >>= collision) +
  ∑ p, adv (I.keyGen >>= plugin p)

theorem sumGames_eq (terms : I.K → ℝ≥0∞)
    (same : ∀ a,
      terms a =
      adv (forgeExp (Trial.fixed I a) sg forge) +
      adv (keyExp (Trial.fixed I a) report) +
      adv (relation a) + adv (collision a) +
      ∑ p, adv (plugin p a)) :
    Trial.average I.keyGen terms = sumGames I sg forge report relation collision plugin := by
  rw [funext same]
  unfold sumGames
  rw [Trial.average_add,Trial.average_add,Trial.average_add,Trial.average_add,
    Trial.sampled_forge,Trial.sampled_key,Trial.average_adv,Trial.average_adv]
  have sums := Trial.average_sum I.keyGen (fun i a => adv (plugin i a))
  rw [sums]
  simp only [Trial.average_adv]

end DeviceBinding.AcceptedTranscript.G9.Sampled
