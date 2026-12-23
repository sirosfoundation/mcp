import CredProofs.Foundations.Law
import CredProofs.Lemmas.Probability.Variation

/-! §IV.A. Charge the exceptional prefix exactly once. -/
namespace CredProofs.Lemmas.Probability.Bind
open OracleComp OracleSpec ENNReal MeasureTheory

theorem prob_bind_le_bad_add {C D : Type} (p : ProbComp C) (k : C → ProbComp D)
    (bad : C → Prop) (event : D → Prop) (b : ℝ≥0∞)
    (bound : ∀ a ∈ support p, ¬bad a → Pr{let z ← k a}[event z] ≤ b) :
    Pr{let z ← p >>= k}[event z] ≤ Pr{let a ← p}[bad a] + b := by
  classical
  let : MeasurableSpace C := ⊤
  let cost := fun a => Pr{let z ← (pure a : ProbComp C)}[bad z]
  have E : ∫⁻ a, cost a ∂𝒟[p] = Pr{let a ← p}[bad a] := by
    have H := prEvent_bind_eq_lintegral_of_discrete p pure bad
    rw [bind_pure] at H
    exact H.symm
  have K : ∫⁻ a, cost a + b ∂𝒟[p] = Pr{let a ← p}[bad a] + b := by
    rw [lintegral_add_right _ Measurable.of_discrete,E]
    simp
  rw [← K,prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_mono_ae (ae_evalDist_of_forall_mem_support p fun a ha => ?_)
  by_cases h : bad a
  · have full : cost a = 1 := by simp [cost,h]
    exact (prEvent_le_one _).trans (le_add_right full.ge)
  exact (bound a ha h).trans (le_add_left le_rfl)

theorem prob_bind_le {A B : Type} (p : Law A) (f : A → Law B) (event : B → Prop)
    (b : Cost) (h : ∀ a, possible p a → probability (f a) event ≤ b) :
    probability (p >>= f) event ≤ b := by
  simpa [probability] using prob_bind_le_bad_add p f (fun _ => False) event b (fun a ha _ => h a ha)

theorem prob_mono {A : Type} (p : Law A) {E F : A → Prop}
    (h : ∀ x, possible p x → E x → F x) : probability p E ≤ probability p F := by
  exact prEvent_mono_of_support p E F h

theorem factor {U B : Type} (p : ProbComp U) (f : U → ProbComp B)
    (test pass : B → Prop) (δ : ℝ≥0∞)
    (bound : ∀ x ∈ support p, Pr{let t ← f x}[test t] ≤ Pr{let t ← f x}[pass t] * δ) :
    Pr{let t ← p >>= f}[test t] ≤ Pr{let t ← p >>= f}[pass t] * δ := by
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum,← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  rw [mul_assoc]
  by_cases hx : x ∈ support p
  · exact mul_le_mul' le_rfl (bound x hx)
  · have zero := not_not.mp (mt (mem_support_iff_prEvent_ne_zero p x).mpr hx)
    simp only [zero,zero_mul,le_refl]

end CredProofs.Lemmas.Probability.Bind
