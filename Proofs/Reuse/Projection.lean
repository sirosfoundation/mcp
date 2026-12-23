-- SPDX-License-Identifier: Apache-2.0
import Spec.Reuse.Observation
import Proofs.Composition.Privacy

/-! One common rule for retaining an honest view. This section does
not need an implementation of the old or the new credential method. -/

namespace Proofs.Observation
open Spec OracleComp OracleSpec ENNReal MeasureTheory
noncomputable section

variable {A B C T : Type} {F γ ε δ μ ν : ℝ≥0∞}

theorem projectFailure {old : ProbComp A} {kept : ProbComp B} {drop : A → B}
    {bad : A → Prop} {reject : B → Prop} (law : drop <$> old =ᵈ kept)
    (test : ∀ t, reject (drop t) → bad t) :
    Pr{let t ← kept}[reject t] ≤ Pr{let t ← old}[bad t] := by
  rw [← law.prEvent_eq,prEvent_map]
  exact prEvent_mono _ _ _ test

theorem projectPrivacy {old fake : ProbComp A} {x y : ProbComp B} {drop : A → B}
    (real : drop <$> old =ᵈ x) (sim : drop <$> fake =ᵈ y) :
    distance x y ≤ distance old fake :=
  (Products.congr_dist real sim).symm.trans_le (Products.distance_map drop _ _)

theorem project {x : Spec.Observation A} {y : Spec.Observation B} {drop : A → B}
    (h : x.Projects y drop) : y.risk ≤ x.risk ∧ y.error ≤ x.error :=
  ⟨projectFailure h.1 h.2.2,projectPrivacy h.1 h.2.1⟩

theorem shiftFailure {x y : ProbComp A} {bad reject : A → Prop}
    (test : ∀ t, reject t → bad t) (actual : distance y x ≤ μ) :
    Pr{let t ← y}[reject t] ≤ Pr{let t ← x}[bad t] + μ := by
  let : MeasurableSpace A := ⊤
  refine (prEvent_mono _ _ _ test).trans ?_
  exact (prEvent_le_prEvent_add_measureETVDist y x bad
    Measurable.of_discrete).trans (add_le_add le_rfl actual)

theorem shiftPrivacy {x a y b : ProbComp A}
    (actual : distance y x ≤ μ) (simCost : distance a b ≤ ν) :
    distance y b ≤ μ + distance x a + ν := by
  let : MeasurableSpace A := ⊤
  refine (measureETVDist_triangle y a b).trans (add_le_add ?_ simCost)
  exact (measureETVDist_triangle y x a).trans (add_le_add actual le_rfl)

theorem shift (x y : Spec.Observation A) (same : ∀ t, y.reject t → x.reject t)
    (actual : distance y.real x.real ≤ μ)
    (simCost : distance x.simulated y.simulated ≤ ν) :
    y.risk ≤ x.risk + μ ∧ y.error ≤ μ + x.error + ν :=
  ⟨shiftFailure same actual,shiftPrivacy actual simCost⟩

/-- The middle comparison involves only the retained output. The
private data used to choose an earlier example never reach the simulator. -/
theorem retained {x : Spec.Observation A} {y : Spec.Observation B} {drop : A → B}
    (z : Spec.Observation B) (h : x.Projects y drop)
    (same : ∀ t, z.reject t → y.reject t)
    (actual : distance z.real y.real ≤ μ) (simCost : distance y.simulated z.simulated ≤ ν)
    (earlier : x.risk ≤ F) (privateOld : x.error ≤ ε) :
    z.risk ≤ F + μ ∧ z.error ≤ μ + ε + ν := by
  obtain ⟨hr,hp⟩ := project h
  obtain ⟨r,p⟩ := shift y z same actual simCost
  exact ⟨r.trans (add_le_add (hr.trans earlier) le_rfl),
    p.trans (add_le_add (add_le_add le_rfl (hp.trans privateOld)) le_rfl)⟩

end
end Proofs.Observation
