-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.OracleReadback
import Socket.Proofs.Unforge.Main

/-! # From fixed-function completeness to every prior cache

Only finitely many oracle addresses are reachable by a terminating
program with finite answer types. For a probability bound on the
*output*, one can pre-read this finite set, then run on a completion
of that cache. The proof does not insert reads in the actual wallet
or claim equality of caches under pre-reading. -/

namespace Socket.OracleObservation
open OracleComp OracleSpec ENNReal

variable {H Chal Y : Type} [DecidableEq H] [SampleableType Chal]

private def cover (xs : List H) (σ : Cache H Chal) : Prop :=
  ∀ x ∈ xs, ∃ v, σ x = some v

private def preload : List H → Program H Chal Unit
  | [] => pure ()
  | h :: t => do
    let _ ← (liftM ((unifSpec + (H →ₒ Chal)).query (.inr h)) : Program H Chal Chal)
    preload t

private theorem cached (x : H) (σ τ : Cache H Chal) (v : Chal)
    (h : (v,τ) ∈ support ((roStep x).run σ)) : τ x = some v := by
  cases hc : σ x with
  | some a =>
    rw [Derived.roStep_run_cached x σ hc] at h
    simp only [support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact hc
  | none =>
    simp [roStep, StateT.run_bind, StateT.run_get, hc, StateT.run_lift, StateT.run_modify] at h
    subst τ
    exact Function.update_self ..

private theorem covered (xs : List H) (σ τ : Cache H Chal) (a : Unit)
    (h : (a,τ) ∈ support ((simulateQ roImpl (preload xs)).run σ)) : cover xs τ := by
  induction xs generalizing σ with
  | nil => simp [cover]
  | cons x xs ih =>
    simp only [preload, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at h
    obtain ⟨⟨v,ρ⟩,first,tail⟩ := h
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨v,(supported_fixed (preload xs) ρ τ a tail).1 i v (cached i σ ρ v first)⟩
    · exact ih ρ tail i hi

omit [DecidableEq H] [SampleableType Chal] in
private theorem sub_cover {T : Type} [Fintype T] (l : T → List H) (σ : Cache H Chal)
    (h : cover ((Finset.univ : Finset T).toList.flatMap l) σ) (i : T) : cover (l i) σ :=
  fun x hx => h x (List.mem_flatMap.mpr ⟨i, by simp, hx⟩)

private theorem finite_reads [Fintype Chal] (p : Program H Chal Y) :
    ∃ xs : List H, ∀ (σ : Cache H Chal) (f : H → Chal), Agrees f σ → cover xs σ →
      output p σ = simulateQ (fnImpl f) p := by
  induction p using OracleComp.inductionOn with
  | pure y => exact ⟨[],fun _ _ _ _ => by simp [output]⟩
  | query_bind t next ih =>
    cases t with
    | inl n =>
      choose l hl using ih
      refine ⟨(Finset.univ : Finset (Fin (n+1))).toList.flatMap l,?_⟩
      intro σ f ok all
      simp only [output, simulateQ_bind, simulateQ_spec_query, roImpl, fnImpl,
        StateT.run_bind, StateT.run_lift, map_bind, bind_assoc, pure_bind]
      exact bind_congr fun i => hl i σ f ok (sub_cover l σ all i)
    | inr x =>
      choose l hl using ih
      refine ⟨x :: (Finset.univ : Finset Chal).toList.flatMap l,?_⟩
      intro σ f ok all
      obtain ⟨v,hv⟩ := all x List.mem_cons_self
      have tail := sub_cover l σ (fun y hy => all y (List.mem_cons_of_mem _ hy)) v
      simp only [output, simulateQ_bind, simulateQ_spec_query, roImpl, fnImpl,
        StateT.run_bind, Derived.roStep_run_cached x σ hv, pure_bind, ok x v hv]
      exact hl v σ f ok tail

/-- A fixed-function bound suffices even with preexisting cache hits
and arbitrarily many retries within the terminating program. -/
theorem lazy_bound [Fintype Chal] [Inhabited Chal] (p : Program H Chal Y)
    (σ : Cache H Chal) (bad : Y → Prop) (δ : ℝ≥0∞)
    (fixed : ∀ f, Pr{let y ← simulateQ (fnImpl f) p}[bad y] ≤ δ) :
    Pr{let z ← (simulateQ roImpl p).run σ}[bad z.1] ≤ δ := by
  obtain ⟨xs,read⟩ := finite_reads p
  have goal : Pr{let y ← output p σ}[bad y] ≤ δ := by
    have E : output (preload xs >>= fun _ => p) σ =
        ((simulateQ roImpl (preload xs)).run σ >>= fun z => output p z.2) := by
      simp only [output,simulateQ_bind,StateT.run_bind,map_bind]
    rw [← (discard (preload xs) p σ).prEvent_eq, E]
    refine Socket.prEvent_bind_le_of_support ((simulateQ roImpl (preload xs)).run σ)
      (fun z => output p z.2) bad ?_
    rintro ⟨u,τ⟩ ht
    let f := fun h => (τ h).getD default
    have ok : Agrees f τ := by intro h v e; simp [f,e]
    change Pr{let y ← output p τ}[bad y] ≤ δ
    rw [read τ f ok (covered xs σ τ u ht)]
    exact fixed f
  simpa only [output,prEvent_map] using goal

end Socket.OracleObservation
