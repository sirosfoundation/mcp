-- SPDX-License-Identifier: Apache-2.0
import Proofs.Composition.Views
import Proofs.Composition.Family

/-!
For a staged holder, charge only earlier failure and the loss on
reached successful states. The typed installation below specializes
to infallible preparation and an explicit pair of components.
-/

namespace Proofs.Composition
open Spec Spec.Presentation OracleComp OracleSpec ENNReal MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {F R U G Context : Type} {L N P : ℕ}
    (c : Commitment F R U G) (a : Core F R U G Context L N)
    (f : Family F R U G Context L N P)

section Conditional
variable {X Y Z : Type} {δ : ℝ≥0∞}
theorem average (p : ProbComp X) (k : X → ProbComp Y) (fail : Y → Prop)
    (bound : ∀ x ∈ support p, Pr{let z ← k x}[fail z] ≤ δ) :
    Pr{let z ← p >>= k}[fail z] ≤ δ := by
  let : MeasurableSpace X := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete]
  exact (lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ bound)).trans
    (by simp)

theorem afterSuccess (p : ProbComp X) (good : X → Prop)
    (k : X → ProbComp Y) (fail : Y → Prop)
    (next : ∀ x ∈ support p, good x → Pr{let z ← k x}[fail z] ≤ δ) :
    Pr{let z ← p >>= k}[fail z] ≤ Pr{let x ← p}[¬ good x] + δ := by
  let : MeasurableSpace X := ⊤
  let cost := fun x => Pr{let y ← (pure x : ProbComp X)}[¬ good y]
  have eq : (∫⁻ x, cost x ∂𝒟[p]) = Pr{let x ← p}[¬ good x] := by
    have H := prEvent_bind_eq_lintegral_of_discrete p pure (fun x => ¬ good x)
    rw [bind_pure] at H
    exact H.symm
  rw [prEvent_bind_eq_lintegral_of_discrete]
  refine le_trans (b := ∫⁻ x, cost x + δ ∂𝒟[p]) ?_ ?_
  · refine lintegral_mono_ae (ae_evalDist_of_forall_mem_support _ ?_)
    intro x hx
    by_cases ok : good x
    · exact (next x hx ok).trans (le_add_left le_rfl)
    · have h : cost x = 1 := by simp [cost,ok]
      rw [h]
      exact (prEvent_le_one _).trans (le_add_right le_rfl)
  · rw [lintegral_add_right _ Measurable.of_discrete,lintegral_const,eq]
    simp

/-- Preparation and core may leave arbitrary state for the next call.
No requirement is imposed on the later calls after a refusal. -/
theorem staged (prep : ProbComp X) (credential : X → ProbComp Y)
    (family : X → Y → ProbComp Z) (ready : X → Prop)
    (pass : X → Y → Prop) (succeeds : X → Y → Z → Prop)
    (verify : X → Y → Z → Prop) {α β γ : ℝ≥0∞}
    (initial : Pr{let x ← prep}[¬ ready x] ≤ α)
    (core : ∀ x ∈ support prep, ready x → Pr{let y ← credential x}[¬ pass x y] ≤ β)
    (rest : ∀ x ∈ support prep, ready x → ∀ y ∈ support (credential x),
      pass x y → Pr{let z ← family x y}[¬ succeeds x y z] ≤ γ)
    (release : ∀ x ∈ support prep, ready x → ∀ y ∈ support (credential x),
      pass x y → ∀ z ∈ support (family x y), succeeds x y z → verify x y z) :
    Pr{let t ← (do
      let x ← prep
      let y ← credential x
      Prod.mk (x,y) <$> family x y)}[¬ verify t.1.1 t.1.2 t.2] ≤ α + β + γ := by
  rw [add_assoc]
  refine le_trans ?_ (add_le_add initial le_rfl)
  refine afterSuccess _ ready _ _ fun x hx ok => ?_
  refine le_trans ?_ (add_le_add (core x hx ok) le_rfl)
  refine afterSuccess _ (pass x) _ _ fun y hy yes => ?_
  rw [prEvent_map]
  exact (prEvent_mono_of_support _ _ _
    (fun z hz => mt (release x hx ok y hy yes z hz))).trans (rest x hx ok y hy yes)

end Conditional

variable (dummy : F)
local notation "V" => (Presentation.view c a f dummy)

theorem failure {α β : ℝ≥0∞} (core : (a.view c).FailureOn c.setup α)
    (family : (f.view c).FailureOn c.setup β) :
    (V).Failure (α + β) := by
  rintro ⟨⟩ ⟨x,pk⟩ w ok
  rw [(realLaw c a f dummy x pk w).prEvent_eq]
  refine average _ _ _ fun u hu => ?_
  unfold realAt
  refine average _ _ _ fun r _ => ?_
  have hw := validInputs c a f x pk w u ok r
  let v := values c a f x w u r
  unfold withProofs
  refine le_trans ?_ (add_le_add (core u hu _ _ hw.1) le_rfl)
  refine afterSuccess _ _ _ _ fun h _ yes => ?_
  erw [prEvent_map]
  refine le_trans ?_ (family u hu _ _ hw.2)
  exact prEvent_mono _ _ _ fun t bad ht =>
    bad ((decision c a f dummy x pk u v h t).mpr ⟨yes,ht⟩)

theorem complete (core : (a.view c).Complete) (family : (f.view c).Complete) :
    (V).Complete := by
  rintro ⟨⟩ ⟨x,pk⟩ w ok
  rw [(realLaw c a f dummy x pk w).prEvent_eq]
  apply (prEvent_eq_one_iff _ _).mpr
  intro out hout
  change out ∈ support (c.setup >>= realAt c a f x pk w) at hout
  erw [mem_support_bind_iff] at hout
  obtain ⟨u,_,hout⟩ := hout
  erw [realAt,mem_support_bind_iff] at hout
  obtain ⟨r,_,hout⟩ := hout
  erw [withProofs,mem_support_bind_iff] at hout
  obtain ⟨h,hh,hout⟩ := hout
  erw [support_map] at hout
  obtain ⟨t,ht,rfl⟩ := hout
  have hw := validInputs c a f x pk w u ok r
  exact (decision c a f dummy x pk u _ h t).mpr
    ⟨(prEvent_eq_one_iff _ _).mp (core _ _ _ hw.1) _ hh,
     (prEvent_eq_one_iff _ _).mp (family _ _ _ hw.2) _ ht⟩

end
end Proofs.Composition
