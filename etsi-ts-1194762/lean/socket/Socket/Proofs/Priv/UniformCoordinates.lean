-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.SharedOpening

/-! # Coordinate laws for uniform finite tuples -/

open OracleComp OracleSpec

namespace Socket

/-- Both marginals of a uniform product have their original uniform laws. -/
theorem uniformFst {A B : Type} [SampleableType A] [SampleableType B] :
    (Prod.fst <$> ($ᵗ (A × B) : ProbComp (A × B))) =ᵈ ($ᵗ A : ProbComp A) := by
  refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
  rw [prEvent_map]
  exact SampleableType.prEvent_uniformSample_fst p

theorem uniformSnd {A B : Type} [SampleableType A] [SampleableType B] :
    (Prod.snd <$> ($ᵗ (A × B) : ProbComp (A × B))) =ᵈ ($ᵗ B : ProbComp B) := by
  refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
  rw [prEvent_map]
  exact (SampleableType.prEvent_uniformSample_equiv (Equiv.prodComm B A) (fun x => p x.2)).symm.trans
    (SampleableType.prEvent_uniformSample_fst p)

private def swapCoordinate {I A : Type} [DecidableEq I] (i : I) : ((I → A) × A) ≃ ((I → A) × A) :=
  let swap : (I → A) × A → (I → A) × A := fun x => (Function.update x.1 i x.2, x.1 i)
  have involutive : Function.Involutive swap := by
    rintro ⟨f, a⟩
    apply Prod.ext
    · funext j
      by_cases hj : j = i
      · subst j
        simp [swap]
      · simp [swap, Function.update_of_ne hj]
    · simp [swap]
  involutive.toPerm swap

/-- A specified coordinate of a uniform tuple is uniform. Exchange it with an independent
scalar without changing the product law. -/
theorem uniformCoordinate {I A : Type} [DecidableEq I] [SampleableType A] [SampleableType (I → A)]
    (i : I) : ((fun f : I → A => f i) <$> ($ᵗ (I → A))) =ᵈ ($ᵗ A : ProbComp A) := by
  let mx : ProbComp ((I → A) × A) := $ᵗ ((I → A) × A)
  have swap : (swapCoordinate i <$> mx) =ᵈ mx :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective (swapCoordinate i).bijective
  have h₁ := (EvalDistEq.map (uniformFst (A := I → A) (B := A)) (fun f => f i)).symm
  have h₂ := (EvalDistEq.map swap Prod.snd).trans (uniformSnd (A := I → A) (B := A))
  simp only [← comp_map] at h₁ h₂
  exact h₁.trans h₂

end Socket
