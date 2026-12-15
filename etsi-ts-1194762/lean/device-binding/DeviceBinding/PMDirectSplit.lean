-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PMDirectUniform

/-! # Exact decomposition of a uniform-mask experiment

This is a distributional comparison, not a resampling instruction.
A fixed exceptional outcome plus the direct sampler reproduces the
ordinary mask program, including any downstream randomized experiment.
Use only when all zero-polynomial outcomes really do have a common law. -/

namespace DeviceBinding.PMDirect

open Pseudonym OracleComp

variable {F A : Type} [Field F] {k : ℕ} (h : 1 ≤ k) (z : F)

def replaceValue (x : F × Openings F k) : F × Openings F k :=
  (value z x.2,correct h z x.2 x.1)

theorem exchange_values : Function.Involutive (replaceValue h z) := by
  rintro ⟨a,m⟩
  apply Prod.ext
  · exact adjusted _ _ _ _
  · change correct h z (correct h z m a) (value z m) = m
    rw [correct_twice,correct_same]

variable [DecidableEq F]

def replaceNonzero (x : F × Fˣ) : F × Fˣ :=
  if h : x.1 = 0 then x else ((x.2 : F),Units.mk0 x.1 h)

theorem exchange_units : Function.Involutive (replaceNonzero (F := F)) := by
  rintro ⟨a,u⟩
  by_cases q : a = 0
  · simp [replaceNonzero,q]
  · simp [replaceNonzero,q,u.ne_zero]

variable [SampleableType F] [SampleableType Fˣ] [SampleableType (Openings F k)]

omit [DecidableEq F] [SampleableType Fˣ] in
theorem uniform_value (f : Openings F k → ProbComp A) :
    (($ᵗ Openings F k) >>= f) =ᵈ
      (do
        let a ← $ᵗ F
        let m ← $ᵗ Openings F k
        f (correct h z m a)) := by
  have E := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (exchange_values h z).bijective).bind_left (fun v => f v.2)
  rw [bind_map_left,SampleableType.uniformSample_prod_eq_bind] at E
  simp only [bind_assoc,pure_bind] at E
  exact (EvalDistEq.bind_const ($ᵗ F) (($ᵗ Openings F k) >>= f)).symm.trans E.symm

theorem scalar_split (f : F → ProbComp A) :
    (($ᵗ F) >>= f) =ᵈ
      (do
        let a ← $ᵗ F
        if a = 0 then f 0 else
          let b ← $ᵗ Fˣ
          f (b : F)) := by
  have E := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (exchange_units (F := F)).bijective).bind_left (fun v => f v.1)
  rw [bind_map_left,SampleableType.uniformSample_prod_eq_bind] at E
  simp only [bind_assoc,pure_bind] at E
  refine EvalDistEq.trans ?_ (E.symm.trans ?_)
  · exact EvalDistEq.bind_right _ fun a => (EvalDistEq.bind_const _ _).symm
  · refine EvalDistEq.bind_right _ fun a => ?_
    by_cases q : a = 0
    · simp only [replaceNonzero,q,dite_true,ite_true]
      exact EvalDistEq.bind_const _ _
    · simp only [replaceNonzero,q,dite_false,ite_false]
      exact EvalDistEq.rfl

theorem split_law (f : Openings F k → ProbComp A) (stop : ProbComp A)
    (abort : ∀ m, value z m = 0 → f m =ᵈ stop) :
    (($ᵗ Openings F k) >>= f) =ᵈ
      (do
        let a ← $ᵗ F
        if a = 0 then stop else
          let r ← $ᵗ Coins F k
          f (mask h z r)) := by
  refine (uniform_value h z f).trans ((scalar_split _).trans ?_)
  refine EvalDistEq.bind_right _ fun a => ?_
  by_cases q : a = 0
  · rw [ite_eq_left q,ite_eq_left q]
    exact (EvalDistEq.bind_right _ fun m =>
      abort (correct h z m 0) (adjusted _ _ _ _)).trans (EvalDistEq.bind_const _ _)
  · rw [ite_eq_right q,ite_eq_right q,SampleableType.uniformSample_prod_eq_bind]
    simp only [bind_assoc,pure_bind]
    exact EvalDistEq.rfl

end DeviceBinding.PMDirect
