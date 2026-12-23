import CredProofs.Lemmas.Probability.Distance

/-! A test separating two distributions forces error at least one half on one input for every common law. -/
namespace CredProofs.Lemmas.Probability.Separated
open OracleComp OracleSpec ENNReal MeasureTheory

open Distance

theorem extreme {A : Type} (p q : Law A) (event : A → Prop)
    (yes : probability p event = 1) (no : probability q event = 0) : distance p q = 1 := by
  let : MeasurableSpace A := ⊤
  refine le_antisymm (measureETVDist_le_one _ _) ?_
  have h : probability p event ≤ probability q event + distance p q :=
    prEvent_le_prEvent_add_measureETVDist p q event Measurable.of_discrete
  rwa [yes,no,zero_add] at h

theorem half_of_disjoint {A : Type} (p : Bool → ProbComp A)
    (gap : distance (p false) (p true) = 1) (s : ProbComp A) :
    ∃ b, 1 / 2 ≤ distance (p b) s := by
  let : MeasurableSpace A := ⊤
  have H : 1 ≤ distance (p false) s + distance (p true) s := by
    rw [← gap]
    exact (measureETVDist_triangle _ s _).trans
      (add_le_add le_rfl (measureETVDist_comm _ _).le)
  rcases le_total (distance (p false) s) (distance (p true) s) with a|a
  · refine ⟨true,(ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr ?_⟩
    rw [mul_two]
    exact H.trans (add_le_add a le_rfl)
  · refine ⟨false,(ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr ?_⟩
    rw [mul_two]
    exact H.trans (add_le_add le_rfl a)

theorem worst {A : Type} (p : Bool → Law A) (gap : distance (p false) (p true) = 1)
    (s : Law A) : ∃ b, (2 : Cost)⁻¹ ≤ distance (p b) s := by
  simpa only [one_div] using half_of_disjoint p gap s

end CredProofs.Lemmas.Probability.Separated
