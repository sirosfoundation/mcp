-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixAttach
import Socket.Credential.MatrixJoin

/-! # Projection of the new verifier and independent setup -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Relay Exchange.Join
variable (d : Description) (e : Extra d)
local notation "D" => (install d e)

def rule : Exchange.Join.Rule D (PrefixView.Answer d) (Option (Reading d e)) where
  leftBad h o x := keptPass d e o.1.1 o.1.2 (h,o.2) ∧
    ¬ ∃ w, x = some w ∧ valid d (dropParams d e h) (dropPacket d e o) w
  rightBad h o y := extraPass d e o.1.1 (h,o.2) ∧
    ¬ ∃ r, y = some r ∧ (extraSystem d e).task.relation h.1
      (predicateInput o.1.1 (0 : Fin (d.P+1)) o.2.1) r
  combine _ x y := x.bind fun w => y.map (extendAnswer d e w)
  detect z x y := x.bind fun w => y.bind fun r => (addedClashes d e z w r).head?
  sound := by
    intro h o x y pass miss
    have H := (pass_iff d e o.1.1 o.1.2 (h,o.2)).mp pass
    by_cases a : ∃ w, x = some w ∧ valid d (dropParams d e h) (dropPacket d e o) w
    · obtain ⟨w,rfl,old⟩ := a
      by_cases b : ∃ r, y = some r ∧ (extraSystem d e).task.relation h.1
          (predicateInput o.1.1 (0 : Fin (d.P+1)) o.2.1) r
      · obtain ⟨r,rfl,ok⟩ := b
        rcases attach d e h o w r old ok with yes|win
        · exact (miss ⟨_,rfl,yes⟩).elim
        · exact Or.inr (Or.inr win)
      · exact Or.inr (Or.inl ⟨H.2,b⟩)
    · exact Or.inl ⟨H.1,a⟩

def expand (h : Params d) (s : e.S) : Params D :=
  (h.1,push (S := d.S) h.2 s)

theorem shrink (h : Params d) (s : e.S) : dropParams d e (expand d e h s) = h := by
  exact congrArg (Prod.mk h.1) (drop_push (S := d.S) h.2 s)

theorem oldFirst :
    Issue.setup D =ᵈ (do let h ← Issue.setup d
                         let s ← e.alg.setup
                         pure (expand d e h s)) := by
  simp only [Issue.setup,publicSetup,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right d.c.setup fun u => EvalDistEq.bind_right d.core.setup fun c => ?_
  let ps := packages (Y := d.S) (fun j => (d.plugins j).setup)
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap e.alg.setup ps (fun s y =>
    pure (expand d e (u,Fin.cons (α := Slots d.S₀ d.S) c y) s)))
  change (do let ys ← (do let s ← e.alg.setup; Fin.cons (α := Slots e.S d.S) s <$> ps)
             pure (u,Fin.cons (α := Slots d.S₀ (Slots e.S d.S)) c ys) : ProbComp (Params D)) =ᵈ _
  simp only [bind_assoc]
  refine EvalDistEq.bind_right e.alg.setup fun s => ?_
  erw [bind_map_left]
  exact EvalDistEq.rfl

theorem extraFirst :
    Issue.setup D =ᵈ (do let s ← e.alg.setup
                         let h ← Issue.setup d
                         pure (expand d e h s)) :=
  (oldFirst d e).trans (EvalDistEq.bind_bind_swap _ _ (fun h s => pure (expand d e h s)))

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
