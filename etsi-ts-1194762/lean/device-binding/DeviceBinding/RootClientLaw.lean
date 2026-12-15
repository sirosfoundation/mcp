-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RootClientTrace

/-! # Exact lazy-table law of the tagged client

The returned trace contains failed queries as well as a possible final
success. The untouched summand of the original cache need not be empty. -/
namespace DeviceBinding.RootProgramming.Client

open Star Socket OracleComp OracleSpec
variable {X Key Answer Proof : Type} [DecidableEq Key] [DecidableEq (X ⊕ Key)]
  [SampleableType Answer]

theorem execution (cs : List (Candidate Key Answer Proof))
    (cache : Cache (X ⊕ Key) Answer) :
    (simulateQ roImpl (call X cs)).run cache =
      combine cache <$> lazy cs (cache ∘ Sum.inr) := by
  induction cs generalizing cache with
  | nil =>
    simp only [call,simulateQ_pure,StateT.run_pure,lazy,map_pure,combine]
    have eq : Sum.elim (cache ∘ Sum.inl) (cache ∘ Sum.inr) = cache := by
      funext i
      cases i <;> rfl
    rw [eq]
  | cons c tail ih =>
    simp only [call,simulateQ_bind,simulateQ_spec_query,roImpl,StateT.run_bind,
      step,lazyStep,map_bind,bind_assoc,pure_bind]
    refine bind_congr fun a => ?_
    let next := Function.update cache (.inr c.key) (some a)
    let right := Function.update (cache ∘ Sum.inr) c.key (some a)
    have h₁ : next ∘ Sum.inl = cache ∘ Sum.inl := by
      funext x
      simp [next]
    have h₂ : next ∘ Sum.inr = right := by
      funext x
      by_cases h : x = c.key
      · subst x
        simp [next,right]
      · simp [next,right,h]
    have split : Sum.elim (cache ∘ Sum.inl) right = next := by
      rw [← h₁,← h₂]
      funext x
      cases x <;> rfl
    cases c.respond a with
    | some y =>
      simp only [simulateQ_pure,StateT.run_pure,map_pure,combine]
      rw [split]
    | none =>
      rw [simulateQ_map,StateT.run_map,ih next,h₂,Functor.map_map,Functor.map_map]
      unfold combine
      rw [h₁]
      rfl

end DeviceBinding.RootProgramming.Client
