-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.VerifierReplay

/-! # Replaying an arbitrary reply-dependent read program

After one real execution of a reader without local coin calls, the
resulting table suffices for deterministic replay under every extension.
The first execution can itself contain fresh, duplicate or old reads.
-/

namespace Socket.Credential.VerifySchedule
open OracleComp OracleSpec OracleObservation

variable {H R A Y : Type}

def Reads (p : Program H R Y) : Prop :=
  IsQueryBoundP p (· matches .inl _) 0

theorem listed (v : A → Program H R Bool) (xs : List A) (h : ∀ a ∈ xs, Reads (v a)) :
    Reads (verify v xs) := by
  have limit := calls v xs (· matches .inl _) (fun _ => 0) h
  simpa [Reads] using limit

variable [DecidableEq H] [SampleableType R]

private theorem retains (x : H) (σ ρ : Cache H R) (r : R)
    (hit : (r,ρ) ∈ support ((roStep x).run σ)) : ρ x = some r := by
  cases atX : σ x with
  | some a =>
    rw [Derived.roStep_run_cached x σ atX,support_pure,Set.mem_singleton_iff,
      Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact atX
  | none =>
    rw [roStep_run_fresh _ _ atX,support_map] at hit
    obtain ⟨_,_,eq⟩ := hit
    cases eq
    exact Function.update_self ..

/-- In the absence of private randomness the path taken fixes every
answer needed to repeat this call, including all subsequent branches. -/
theorem Reads.recorded {p : Program H R Y} (h : Reads p)
    {σ τ : Cache H R} {y : Y} (run : (y,τ) ∈ support ((simulateQ roImpl p).run σ)) :
    Covered τ p ∧ ∀ f : H → R, Agrees f τ → simulateQ (fnImpl f) p = pure y := by
  induction p using OracleComp.inductionOn generalizing σ with
  | pure a =>
    simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff,
      Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨.pure _,fun _ _ => by simp⟩
  | query_bind t k ih =>
    rw [Reads,isQueryBoundP_query_bind_iff] at h
    cases t with
    | inl n => simp at h
    | inr x =>
      simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,
        mem_support_bind_iff] at run
      obtain ⟨⟨r,ρ⟩,first,tail⟩ := run
      have cell := retains x σ ρ r first
      have later := (supported_fixed (k r) ρ τ y tail).1 x r cell
      obtain ⟨cover,fixed⟩ := ih r (by simpa [Reads] using h.2 r) tail
      refine ⟨.read x r k later cover,fun f hf => ?_⟩
      simp only [simulateQ_bind,simulateQ_spec_query,fnImpl,pure_bind,hf x r later]
      exact fixed f hf

theorem Reads.repeat {p : Program H R Y} (h : Reads p)
    {σ τ : Cache H R} {y : Y} (run : (y,τ) ∈ support ((simulateQ roImpl p).run σ))
    (ρ : Cache H R) (e : Extends ρ τ) :
    (simulateQ roImpl p).run ρ = pure (y,ρ) := by
  let f := fun k => (ρ k).getD (Classical.arbitrary R)
  have hf : Agrees f ρ := by intro k r hr; simp [f,hr]
  obtain ⟨covered,fixed⟩ := h.recorded run
  rw [(covered.mono e).run f hf,fixed f (fun k r hr => hf k r (e k r hr)),map_pure]

/-- A returned packet fixes a public read program and a decision on its
answers. Local correctness reduces to checking the answers obtained
while producing this packet. -/
theorem Reads.checked {p : Program H R Y} (h : Reads p)
    {σ τ : Cache H R} {y : Y} (run : (y,τ) ∈ support ((simulateQ roImpl p).run σ))
    (test : Y → Bool) (ok : test y = true) :
    Pass τ (p >>= fun a => pure (test a)) ∧ Covered τ (p >>= fun a => pure (test a)) := by
  obtain ⟨c,fixed⟩ := h.recorded run
  refine ⟨fun f hf b hb => ?_,c.bind fun _ => .pure _⟩
  simpa only [simulateQ_bind,fixed f hf,pure_bind,simulateQ_pure,support_pure,
    Set.mem_singleton_iff,ok] using hb

/-- Even when verification needs previously uncached addresses, its
actual first result and all subsequent extensions permit strict replay.
This statement applies to both rejection and acceptance. -/
theorem afterFirst (v : A → Program H R Bool) (xs : List A)
    (h : ∀ a ∈ xs, Reads (v a)) (σ : Cache H R) {z : Bool × Cache H R}
    (run : z ∈ support ((simulateQ roImpl (verify v xs)).run σ)) :
    Extends z.2 σ ∧ ∀ ρ, Extends ρ z.2 →
      (simulateQ roImpl (verify v xs)).run ρ = pure (z.1,ρ) :=
  ⟨(supported_fixed _ σ z.2 z.1 run).1,(listed v xs h).repeat run⟩

end Socket.Credential.VerifySchedule
