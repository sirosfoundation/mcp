-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.S3.Cache

/-!
# P2.3 (S3) Mixtures with equal public parts

`tv_mix`: draw `x ← mx` and run `f x`, against `y ← my` and `g y`. If the public parts `kx x` and
`ky y` have the same distribution, and `f x`, `g y` are within `ε` whenever `kx x = ky y`, the two
are within `ε`. (For each event `A` and public value `k`, compare with the least probability of
`A` under `g y` over the `y` with `ky y = k`.) In S3 the draws are the two credentials' fresh
openings and the public part is the public data.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

theorem lintegral_comp_evalDist {X K : Type} (mx : ProbComp X) (k : X → K) (R : K → ℝ≥0∞) :
    letI : MeasurableSpace X := ⊤
    letI : MeasurableSpace K := ⊤
    ∫⁻ x, R (k x) ∂𝒟[mx] = ∫⁻ y, R y ∂𝒟[k <$> mx] := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace K := ⊤
  rw [evalDist_map mx Measurable.of_discrete,
    lintegral_map Measurable.of_discrete Measurable.of_discrete]

/-- One side of `tv_mix`. -/
theorem mix_le {X Y K T : Type} (mx : ProbComp X) (my : ProbComp Y) (kx : X → K) (ky : Y → K)
    (hk : (kx <$> mx) =ᵈ (ky <$> my)) (f : X → ProbComp T) (g : Y → ProbComp T) (ε : ℝ≥0∞)
    (h : ∀ x ∈ support mx, ∀ y ∈ support my, kx x = ky y →
      letI : MeasurableSpace T := ⊤
      measureETVDist (f x) (g y) ≤ ε) (A : Set T) :
    Pr{let t ← mx >>= f}[t ∈ A] ≤ Pr{let t ← my >>= g}[t ∈ A] + ε := by
  let : MeasurableSpace T := ⊤
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace Y := ⊤
  let : MeasurableSpace K := ⊤
  let R : K → ℝ≥0∞ := fun k => ⨅ (y : Y) (_ : y ∈ support my ∧ ky y = k),
    Pr{let t ← g y}[t ∈ A]
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  calc ∫⁻ x, Pr{let t ← f x}[t ∈ A] ∂𝒟[mx]
      ≤ ∫⁻ x, (R (kx x) + ε) ∂𝒟[mx] := by
        refine lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ fun x hx => ?_)
        simp only [R]
        rw [ENNReal.iInf_add]
        refine le_iInf fun y => ?_
        rw [ENNReal.iInf_add]
        refine le_iInf fun hy => ?_
        have hA : MeasurableSet A := MeasurableSet.of_discrete
        have := (ENNReal.absDiff_le_iff.1 ((measure_absDiff_apply_le_measureETVDist (f x) (g y)
          hA).trans (h x hx y hy.1 hy.2.symm))).1
        have hP : ∀ mz : ProbComp T, Pr{let t ← mz}[t ∈ A] = 𝒟[mz] A := fun mz => by
          rw [prEvent_eq_evalDist mz (· ∈ A) hA.mem, Set.ofPred_mem_eq]
        rwa [hP, hP]
    _ = (∫⁻ x, R (kx x) ∂𝒟[mx]) + ε * 𝒟[mx] Set.univ := by
        rw [lintegral_add_right _ Measurable.of_discrete, lintegral_const]
    _ ≤ (∫⁻ x, R (kx x) ∂𝒟[mx]) + ε :=
        add_le_add le_rfl (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))
    _ = (∫⁻ y, R (ky y) ∂𝒟[my]) + ε := by
        rw [lintegral_comp_evalDist mx kx R, lintegral_comp_evalDist my ky R, hk.evalDist_eq]
    _ ≤ _ := by
        refine add_le_add (lintegral_mono_ae (ae_evalDist_of_forall_mem_support _
          fun y hy => ?_)) le_rfl
        exact iInf₂_le y ⟨hy, rfl⟩

/-- **Mixtures with equal public parts.** -/
theorem tv_mix {X Y K T : Type} (mx : ProbComp X) (my : ProbComp Y) (kx : X → K) (ky : Y → K)
    (hk : (kx <$> mx) =ᵈ (ky <$> my)) (f : X → ProbComp T) (g : Y → ProbComp T) (ε : ℝ≥0∞)
    (h : ∀ x ∈ support mx, ∀ y ∈ support my, kx x = ky y →
      letI : MeasurableSpace T := ⊤
      measureETVDist (f x) (g y) ≤ ε) :
    letI : MeasurableSpace T := ⊤
    measureETVDist (mx >>= f) (my >>= g) ≤ ε := by
  let : MeasurableSpace T := ⊤
  refine iSup_le fun A => ?_
  have hA := A.2
  have hP : ∀ mz : ProbComp T, 𝒟[mz] A.1 = Pr{let t ← mz}[t ∈ A.1] := fun mz => by
    rw [prEvent_eq_evalDist mz (· ∈ A.1) hA.mem, Set.ofPred_mem_eq]
  rw [hP, hP]
  refine ENNReal.absDiff_le_iff.2 ⟨mix_le mx my kx ky hk f g ε h A.1, ?_⟩
  refine mix_le my mx ky kx hk.symm g f ε (fun y hy x hx e => ?_) A.1
  rw [measureETVDist_comm]
  exact h x hx y hy e.symm

end Socket
