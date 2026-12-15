-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Oracle

/-! # Projecting a program onto its part of a larger lazy oracle

For a fixed address injection, the projection retains all and only
the cells in its image, including entries already cached before the
program began. The program can adapt its next query to earlier replies.
There is no assertion of independence from the surrounding client.
-/

open OracleComp OracleSpec
namespace Socket.Credential.OracleImage

variable {D H R : Type} (embed : D → H)

def translate : QueryImpl (unifSpec + (D →ₒ R)) (OracleComp (unifSpec + (H →ₒ R))) :=
  fun i => match i with
  | .inl n => liftM ((unifSpec + (H →ₒ R)).query (.inl n))
  | .inr d => liftM ((unifSpec + (H →ₒ R)).query (.inr (embed d)))

def project (c : Cache H R) : Cache D R := c ∘ embed

variable [DecidableEq H] [DecidableEq D]

theorem write (inj : Function.Injective embed) (σ : Cache H R) (d : D) (v : Option R) :
    project embed (Function.update σ (embed d) v) = Function.update (project embed σ) d v := by
  funext x
  by_cases hx : x = d
  · subst x
    simp [project]
  · simp [project,Function.update_of_ne hx,Function.update_of_ne (inj.ne hx)]

omit [DecidableEq D] in
theorem outside (σ : Cache H R) (h : H) (v : Option R) (unused : ∀ d, embed d ≠ h) :
    project embed (Function.update σ h v) = project embed σ := by
  funext x
  exact Function.update_of_ne (unused x) _ _

variable [SampleableType R]

theorem one (inj : Function.Injective embed) (σ : Cache H R)
    (i : (unifSpec + (D →ₒ R)).Domain) :
    (fun z => (z.1,project embed z.2)) <$> (simulateQ roImpl (translate embed i)).run σ =
      (roImpl i).run (project embed σ) := by
  rcases i with c | d
  · simp [translate,roImpl,StateT.run,StateT.lift]
  · simp only [translate,simulateQ_spec_query,roImpl]
    have cell : project embed σ d = σ (embed d) := rfl
    cases hc : σ (embed d) <;>
      simp only [roStep,StateT.run_bind,StateT.run_get,pure_bind,cell,hc,StateT.run_pure,
        StateT.run_lift,StateT.run_modify,map_bind,map_pure,bind_assoc,write embed inj]

theorem run (inj : Function.Injective embed) (σ : Cache H R)
    {α : Type} (P : OracleComp (unifSpec + (D →ₒ R)) α) :
    (fun z => (z.1,project embed z.2)) <$>
      (simulateQ roImpl (simulateQ (translate embed) P)).run σ =
      (simulateQ roImpl P).run (project embed σ) := by
  induction P using OracleComp.inductionOn generalizing σ with
  | pure x => simp
  | query_bind i f ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,map_bind]
    rw [← one embed inj σ i,bind_map_left]
    exact bind_congr fun z => ih z.1 z.2

end Socket.Credential.OracleImage
