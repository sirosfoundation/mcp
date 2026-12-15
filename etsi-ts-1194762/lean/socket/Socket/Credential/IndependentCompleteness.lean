-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IndependentSimulation

/-! # Completeness in the same independent-package experiment

Keep commitment rejection distinct from errors of the components.
In particular, perfect components do not remove a preparation abort. -/
namespace Socket.Credential.Independent

open OracleComp OracleSpec ENNReal MeasureTheory

variable {n : ℕ} {Y : Fin n → Type}

theorem packages_marginal (p : (i : Fin n) → ProbComp (Y i)) (i : Fin n) :
    (fun z => z i) <$> packages p =ᵈ p i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [packages,map_bind]
    cases i using Fin.cases with
    | zero =>
      simp only [Functor.map_map,Fin.cons_zero]
      exact EvalDistEq.trans (my := p 0 >>= pure)
        (EvalDistEq.bind_right _ (fun a => by
          simp only [map_eq_bind_pure_comp, Function.comp_def]
          exact EvalDistEq.bind_const _ _)) (by simp)
    | succ i =>
      simp only [Functor.map_map,Fin.cons_succ]
      exact (EvalDistEq.bind_const _ _).trans (ih (Y := fun j => Y j.succ) (fun j => p j.succ) i)

theorem packages_failure (p : (i : Fin n) → ProbComp (Y i)) (bad : ∀ i, Y i → Prop)
    (ε : Fin n → ℝ≥0∞) (each : ∀ i, Pr{let y ← p i}[bad i y] ≤ ε i) :
    Pr{let z ← packages p}[∃ i, bad i (z i)] ≤ ∑ i, ε i := by
  refine (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have one := each i
  rwa [← (packages_marginal p i).prEvent_eq,prEvent_map] at one

namespace Layout
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
  {N : ℕ} {W : Fin n → Type} (X : Layout G N n) (pg : PedGens G)

abbrev Verifier (Y : Fin n → Type) := (i : Fin n) → (Fin (X.width i) → G) → Y i → Prop

def verified (check : X.Verifier Y) (out : Transcript G N Y) : Prop :=
  X.gate out.1 = true ∧ ∃ z, out.2 = some z ∧ ∀ i, check i (out.1 ∘ X.select i) (z i)

theorem boundedCompleteness (real : X.Honest F W Y) (check : X.Verifier Y)
    (m : Fin N → F) (w : ∀ i, W i) (ε : Fin n → ℝ≥0∞)
    (localBounds : ∀ r, let C := commitments pg m r
                        X.gate C = true → ∀ i, Pr{let y ← X.realPackages real m r w C i}[
                          ¬ check i (C ∘ X.select i) y] ≤ ε i) :
    Pr{let out ← X.present pg real m w}[¬ X.verified check out] ≤
      Pr{let r ← ($ᵗ (Fin N → F) : ProbComp _)}[X.gate (commitments pg m r) = false] + ∑ i, ε i := by
  classical
  let : MeasurableSpace (Fin N → F) := ⊤
  let draw := ($ᵗ (Fin N → F) : ProbComp _)
  let gateFail (r : Fin N → F) := X.gate (commitments pg m r) = false
  let charge (r : Fin N → F) := Pr{let x ← (pure r : ProbComp _)}[gateFail x]
  have avg : ∫⁻ r, (charge r + ∑ i, ε i) ∂𝒟[draw] =
      Pr{let r ← draw}[gateFail r] + ∑ i, ε i := by
    rw [lintegral_add_right _ Measurable.of_discrete,lintegral_const]
    have eq : ∫⁻ r, charge r ∂𝒟[draw] = Pr{let r ← draw}[gateFail r] := by
      have h := prEvent_bind_eq_lintegral_of_discrete draw pure gateFail
      rw [bind_pure] at h
      exact h.symm
    simp [eq]
  rw [← avg,present,prEvent_bind_eq_lintegral_of_discrete]
  apply lintegral_mono
  intro r
  let C := commitments pg m r
  dsimp only [release]
  cases ok : X.gate (commitments pg m r) with
  | false =>
    have full : charge r = 1 := by simp [charge,gateFail,ok]
    rw [full]
    exact (prEvent_le_one _).trans (le_add_right le_rfl)
  | true =>
    simp only [ite_true,prEvent_map]
    refine le_trans ?_ (le_add_left le_rfl)
    refine (prEvent_mono _ _ _ ?_).trans
      (packages_failure _ (fun i y => ¬ check i (C ∘ X.select i) y) ε (localBounds r ok))
    intro z h
    by_contra! hgood
    exact h ⟨ok,z,rfl,hgood⟩

theorem perfectCompleteness (real : X.Honest F W Y) (check : X.Verifier Y)
    (m : Fin N → F) (w : ∀ i, W i) (noAbort : ∀ r, X.gate (commitments pg m r) = true)
    (localPerfect : ∀ r, let C := commitments pg m r
                         ∀ i, Pr{let y ← X.realPackages real m r w C i}[check i (C ∘ X.select i) y] = 1) :
    Pr{let out ← X.present pg real m w}[X.verified check out] = 1 := by
  apply (OracleComp.prEvent_eq_one_iff _ _).mpr
  intro out hout
  rw [present,mem_support_bind_iff] at hout
  obtain ⟨r,_,h⟩ := hout
  simp only [release,noAbort,ite_true,support_map] at h
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨noAbort r,z,rfl,fun i =>
    (OracleComp.prEvent_eq_one_iff _ _).mp (localPerfect r i) _ (packages_support _ hz i)⟩

end Layout
end Socket.Credential.Independent
