-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
-- The affine calculation also occurs in MatrixConditional.
import Proofs.Reuse.Projection

/-! Restore the missing part of an observable transcript. A single
public kernel must serve for both experiments, even off real support. -/

namespace Proofs.Observation
open Spec OracleComp OracleSpec ENNReal MeasureTheory
noncomputable section

variable {A B C T : Type} {F γ ε δ μ ν : ℝ≥0∞}

theorem rebuild {x : Spec.Observation A} {y : Spec.Observation B}
    (keep : T → B) (tape : ProbComp T) (finish : T → ProbComp A)
    (append : B → ProbComp A)
    (real : x.real =ᵈ tape >>= finish) (kept : keep <$> tape =ᵈ y.real)
    (close : ∀ t ∈ support tape, distance (finish t) (append (keep t)) ≤ δ) :
    distance x.real (y.real >>= append) ≤ δ := by
  refine (Products.congr_dist real (kept.symm.bind_left append)).trans_le ?_
  rw [bind_map_left]
  exact Composition.distanceAverage _ _ _ close

theorem restoreFailure {full : ProbComp A} {kept : ProbComp B} {drop : A → B}
    {bad : A → Prop} {reject : B → Prop} (law : drop <$> full =ᵈ kept)
    (additional : Pr{let z ← full}[bad z ∧ ¬ reject (drop z)] ≤ γ) :
    Pr{let t ← full}[bad t] ≤ Pr{let t ← kept}[reject t] + γ := by
  rw [← law.prEvent_eq,prEvent_map]
  refine le_trans ?_ (add_le_add le_rfl additional)
  refine (prEvent_mono _ _ _ ?_).trans (prEvent_or_le _ _ _)
  intro z fail
  exact or_iff_not_imp_left.mpr fun h => ⟨fail,h⟩

theorem restorePrivacy {x y : ProbComp A} {a b : ProbComp B}
    (append : B → ProbComp A) (simulated : y =ᵈ b >>= append)
    (close : distance x (a >>= append) ≤ δ) :
    distance x y ≤ δ + distance a b := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  refine (Products.congr_dist EvalDistEq.rfl simulated).trans_le ?_
  exact (measureETVDist_triangle _ (a >>= append) _).trans
    (add_le_add close (measureETVDist_bind_le _ _ _ Measurable.of_discrete))

theorem restore {full : Spec.Observation A} {keep : Spec.Observation B}
    {drop : A → B} (projection : full.Projects keep drop)
    (append : B → ProbComp A)
    (simulated : full.simulated =ᵈ keep.simulated >>= append)
    (close : distance full.real (keep.real >>= append) ≤ δ)
    (additional : Pr{let z ← full.real}[full.reject z ∧ ¬ keep.reject (drop z)] ≤ γ) :
    full.risk ≤ keep.risk + γ ∧ full.error ≤ δ + keep.error :=
  ⟨restoreFailure projection.1 additional,restorePrivacy append simulated close⟩

/-- This transfer uses only the real experiments and their rejection tests. -/
theorem failureOnly {old : ProbComp A} {new : ProbComp B} {left right : ProbComp C}
    {bad : A → Prop} {fail : B → Prop} {reject : C → Prop}
    {drop : A → C} {erase : B → C}
    (prior : drop <$> old =ᵈ left) (test : ∀ t, reject (drop t) → bad t)
    (current : erase <$> new =ᵈ right)
    (additional : Pr{let z ← new}[fail z ∧ ¬ reject (erase z)] ≤ γ)
    (earlier : Pr{let t ← old}[bad t] ≤ F) (actual : distance right left ≤ μ) :
    Pr{let t ← new}[fail t] ≤ F + γ + μ := by
  rw [add_right_comm F γ μ]
  have low := (projectFailure prior test).trans earlier
  have mid := shiftFailure (bad := reject) (reject := reject) (fun _ h => h) actual
  exact (restoreFailure current additional).trans
    (add_le_add (mid.trans (add_le_add low le_rfl)) le_rfl)

/-- No verifier decision or completeness hypothesis appears here. -/
theorem privacyOnly {old oldSim : ProbComp A} {new newSim : ProbComp B}
    {left leftSim right rightSim : ProbComp C} {drop : A → C}
    (prior : drop <$> old =ᵈ left) (projectSim : drop <$> oldSim =ᵈ leftSim)
    (append : C → ProbComp B) (sim : newSim =ᵈ rightSim >>= append)
    (close : distance new (right >>= append) ≤ δ)
    (earlier : distance old oldSim ≤ ε) (actual : distance right left ≤ μ)
    (simCost : distance leftSim rightSim ≤ ν) :
    distance new newSim ≤ δ + (μ + ε + ν) := by
  have low := (projectPrivacy prior projectSim).trans earlier
  exact (restorePrivacy append sim close).trans
    (add_le_add le_rfl ((shiftPrivacy actual simCost).trans
      (add_le_add (add_le_add le_rfl low) le_rfl)))

private theorem affine (a b : ℝ≥0∞) (ha : a ≤ 1) (hb : b ≤ 1) :
    a + (1 - a) * b = a * (1 - b) + b := by
  have E : a * (1 - b) + a * b = a := by rw [← mul_add,tsub_add_cancel_of_le hb,mul_one]
  have H : a * b + (1 - a) * b = b := by rw [← add_mul,add_tsub_cancel_of_le ha,one_mul]
  exact (congrArg (fun x => x + (1 - a) * b) E.symm).trans
    ((add_assoc _ _ _).trans (congrArg (fun x => a * (1 - b) + x) H))

/-- The extra failure is measured only on retained successes. This
also covers a zero-probability success event without division. -/
theorem conditional {r : ℝ≥0∞} (old : r ≤ F) (hf : F ≤ 1) (hg : γ ≤ 1) :
    r + (1 - r) * γ ≤ F + (1 - F) * γ := by
  rw [affine _ _ (old.trans hf) hg,affine _ _ hf hg]
  exact add_le_add (mul_le_mul' old le_rfl) le_rfl

end
end Proofs.Observation
