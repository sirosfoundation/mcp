-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Proofs.Priv.UniformFilter
import Socket.Credential.MultiRefusal

/-! Split a uniform signing draw into the observer flag and a conditionally successful reply. Only the comparison proof uses that reply sampler. -/
namespace Socket.Credential.MultiUser
open Socket.Credential Star Socket OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


variable {D R : Type} [Fintype D] [SampleableType D] [Inhabited R] (f : D → Option R)
def liveDraw (d : D) : Prop := (f d).isSome = true
open Classical in
noncomputable def pending : ProbComp R :=
  if _h : Nonempty (Subtype (liveDraw f)) then
    letI : SampleableType (Subtype (liveDraw f)) := SampleableType.ofFintype _
    (fun d : Subtype (liveDraw f) => (f d.val).getD default) <$> ($ᵗ Subtype (liveDraw f))
  else pure default

theorem pending_law :
    (f <$> ($ᵗ D)) =ᵈ (do
      let b ← (fun d => (f d).isNone) <$> ($ᵗ D)
      if b then pure none else some <$> pending f) := by
  classical
  rw [map_eq_bind_pure_comp,bind_map_left]
  by_cases h : Nonempty (Subtype (liveDraw f))
  · let : SampleableType (Subtype (liveDraw f)) := SampleableType.ofFintype _
    let g : Subtype (liveDraw f) → ProbComp (Option R) := fun d => pure (some ((f d.val).getD default))
    refine EvalDistEq.trans ?_ ((uniformFilter_bind (liveDraw f) g (pure none)).trans ?_)
    · apply EvalDistEq.bind_right
      intro d
      by_cases ok : liveDraw f d
      · simp only [ok,dite_eq_left,g,Function.comp_apply]
        unfold liveDraw at ok
        cases e : f d <;> simp_all
      · simp only [ok,Function.comp_apply]
        unfold liveDraw at ok
        cases e : f d with
        | none => exact EvalDistEq.rfl
        | some a => exact (ok (by simp [e])).elim
    · apply EvalDistEq.bind_right
      intro d
      simp only [pending,dite_eq_left h,map_eq_bind_pure_comp]
      cases e : f d <;> simp [liveDraw,e,g,Function.comp_def]
  · apply EvalDistEq.bind_right
    intro d
    have H : ¬ liveDraw f d := fun a => h ⟨d,a⟩
    unfold liveDraw at H
    cases e : f d <;> simp_all
end Socket.Credential.MultiUser
