-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryPreNonceReductions

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec Socket ENNReal

/-- The six trials of the selected authentication bound for a fixed enrollment. -/
structure EnrollmentTrials where
  strong : ProbComp Bool
  tomRelation : ProbComp Bool
  deviceRelation : ProbComp Bool
  issuerForge : ProbComp Bool
  issuerKey : ProbComp Bool
  bbsRelation : ProbComp Bool

/-- Draw the same enrollment distribution before each of the six trials. -/
noncomputable def EnrollmentTrials.average {S : Type} (draw : ProbComp S) (trials : S → EnrollmentTrials) : EnrollmentTrials :=
  ⟨draw >>= fun s => (trials s).strong,
   draw >>= fun s => (trials s).tomRelation,
   draw >>= fun s => (trials s).deviceRelation,
   draw >>= fun s => (trials s).issuerForge,
   draw >>= fun s => (trials s).issuerKey,
   draw >>= fun s => (trials s).bbsRelation⟩

/-- The probability contribution from the three local recovery games and their shared error. -/
noncomputable def EnrollmentTrials.recovery (g : EnrollmentTrials) (err : ℝ≥0∞) : ℝ≥0∞ :=
  adv g.strong + adv g.tomRelation + adv g.deviceRelation + err

/-- The three games involving the BBS issuer or its generators. -/
noncomputable def EnrollmentTrials.issuer (g : EnrollmentTrials) : ℝ :=
  (adv g.issuerForge).toReal + (adv g.issuerKey).toReal + (adv g.bbsRelation).toReal

private theorem recovery_ne_top (g : EnrollmentTrials) (err : ℝ≥0∞) (finite : err ≠ ∞) :
    g.recovery err ≠ ∞ := by
  unfold EnrollmentTrials.recovery adv
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, prEvent_ne_top _⟩, prEvent_ne_top _⟩, finite⟩

private theorem recovery_toReal (g : EnrollmentTrials) (err : ℝ≥0∞) (finite : err ≠ ∞) :
    (g.recovery err).toReal = (adv g.strong).toReal + (adv g.tomRelation).toReal +
      (adv g.deviceRelation).toReal + err.toReal := by
  unfold EnrollmentTrials.recovery adv
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, prEvent_ne_top _⟩, prEvent_ne_top _⟩) finite,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, prEvent_ne_top _⟩) (prEvent_ne_top _),
    ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)]

/-- Pointwise finite public-table covers admit one common finite cover over all enrollment keys. -/
theorem commonEnrollmentFootprint {S K : Type} [Fintype S] [DecidableEq K]
    (holds : S → Finset K → Prop)
    (point : ∀ s, ∃ footprint, ∀ keys, footprint ⊆ keys → holds s keys) :
    ∃ footprint, ∀ keys, footprint ⊆ keys → ∀ s, holds s keys := by
  classical
  choose footprint covers using point
  refine ⟨Finset.univ.biUnion footprint, fun keys incl s => covers s keys ?_⟩
  intro k hk
  exact incl (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hk⟩)

/-- Averaging the actual trials keeps all six probabilities and permits clipping the
sum of the three recovery probabilities after averaging. -/
theorem averageEnrollmentQuadratic {S : Type} (draw : ProbComp S) (accept : S → ProbComp Bool)
    (trials : S → EnrollmentTrials) (Q N cost : ℝ) (err : ℝ≥0∞)
    (Qone : 1 ≤ Q) (Nnonneg : 0 ≤ N) (costNonneg : 0 ≤ cost)
    (point : ∀ s ∈ support draw,
      (adv (accept s)).toReal ^ 2 ≤ Q * ((min 1 ((trials s).recovery err)).toReal +
        (trials s).issuer + cost + (adv (accept s)).toReal / N)) :
    let p := (adv (draw >>= accept)).toReal
    let g := EnrollmentTrials.average draw trials
    p ^ 2 ≤ Q * ((min 1 (g.recovery err)).toReal + g.issuer + cost + p / N) := by
  intro p g
  rcases le_total (g.recovery err) 1 with below | above
  · have errLe : err ≤ g.recovery err := by unfold EnrollmentTrials.recovery; exact le_add_left le_rfl
    have finite : err ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (errLe.trans below)
    let games := fun i : Fin 6 => fun s : S =>
      ![(trials s).strong, (trials s).tomRelation, (trials s).deviceRelation,
         (trials s).issuerForge, (trials s).issuerKey, (trials s).bbsRelation] i
    have unrestricted := mix_rate_const_family draw accept games Q N (err.toReal + cost) (by
      intro s hs
      have bound := point s hs
      have widen := ENNReal.toReal_mono (recovery_ne_top (trials s) err finite)
        (min_le_right 1 ((trials s).recovery err))
      refine bound.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      simp only [games, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero, EnrollmentTrials.issuer, adv]
      rw [recovery_toReal _ _ finite] at widen
      linarith)
    rw [min_eq_right below, recovery_toReal _ _ finite]
    simp only [games, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero] at unrestricted
    simp only [g, p, EnrollmentTrials.average, EnrollmentTrials.issuer, adv]
    linarith
  · rw [min_eq_left above, ENNReal.toReal_one]
    have hp : p ≤ 1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
        (show adv (draw >>= accept) ≤ 1 from prEvent_le_one _)
    have nonneg : 0 ≤ p := ENNReal.toReal_nonneg
    have square : p ^ 2 ≤ 1 := by nlinarith
    have addends : 1 ≤ 1 + g.issuer + cost + p / N := by
      have issuerNonneg : 0 ≤ g.issuer := by unfold EnrollmentTrials.issuer; positivity
      linarith [div_nonneg nonneg Nnonneg]
    have scaled := mul_le_mul_of_nonneg_left addends (show 0 ≤ Q by linarith)
    rw [mul_one] at scaled
    exact square.trans (Qone.trans scaled)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
