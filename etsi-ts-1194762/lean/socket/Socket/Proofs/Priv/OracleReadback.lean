-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.DiscardedQueries
/-! # Every supported lazy-oracle path agrees with its final table -/
open OracleComp OracleSpec
namespace Socket.OracleObservation
variable {K V A : Type} [DecidableEq K] [SampleableType V]

def Extends (later earlier : Cache K V) : Prop :=
  ∀ k v, earlier k = some v → later k = some v

def Agrees (f : K → V) (c : Cache K V) : Prop :=
  ∀ k v, c k = some v → f k = v

private theorem read_step (k : K) (σ τ : Cache K V) (v : V)
    (h : (v,τ) ∈ support ((roStep k).run σ)) : Extends τ σ ∧ τ k = some v := by
  cases hc : σ k with
  | some a =>
    rw [Derived.roStep_run_cached k σ hc] at h
    simp only [support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨fun _ _ he => he,hc⟩
  | none =>
    simp [roStep, StateT.run_bind, StateT.run_get, hc, StateT.run_lift, StateT.run_modify] at h
    obtain rfl := h
    refine ⟨fun i a ha => ?_,Function.update_self ..⟩
    have ne : i ≠ k := fun he => by subst i; simp [hc] at ha
    simpa [ne] using ha

/-- Each final cache extends the initial one. Completing the final cache to
any total oracle reproduces the same prover output with positive support. -/
theorem supported_fixed (p : Program K V A) (σ τ : Cache K V) (a : A)
    (h : (a,τ) ∈ support ((simulateQ roImpl p).run σ)) :
    Extends τ σ ∧ ∀ f : K → V, Agrees f τ → a ∈ support (simulateQ (fnImpl f) p) := by
  induction p using OracleComp.inductionOn generalizing σ with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨fun _ _ he => he, fun _ _ => by simp⟩
  | query_bind t next ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, mem_support_bind_iff] at h
    obtain ⟨⟨answer,μ⟩,first,tail⟩ := h
    obtain ⟨larger, replay⟩ := ih answer μ tail
    cases t with
    | inl t =>
      change (answer,μ) ∈ support ((liftM (unifSpec.query t) : ProbComp _) >>= fun x => pure (x,σ)) at first
      rw [mem_support_bind_iff] at first
      obtain ⟨answer',ha,he⟩ := first
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      refine ⟨larger, fun f hf => ?_⟩
      simp only [simulateQ_bind, simulateQ_spec_query, fnImpl, mem_support_bind_iff]
      exact ⟨_,ha,replay f hf⟩
    | inr k =>
      obtain ⟨mono,read⟩ := read_step k σ μ answer first
      refine ⟨fun i v hv => larger i v (mono i v hv),fun f hf => ?_⟩
      have fix : f k = answer := hf k answer (larger k answer read)
      simpa only [simulateQ_bind, simulateQ_spec_query, fnImpl, pure_bind,fix] using replay f hf

end Socket.OracleObservation
