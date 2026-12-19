-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixBinding
import Socket.Credential.MatrixJoin
import Socket.Credential.MatrixFamilyGame

/-! # Two projections at arbitrary statements and one binding report -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Relay
variable (d : Description)
def rule : Join.Rule d (Option (Cred d)) (Option (Witness d)) where
  leftBad h o x :=
    d.core.check h.1 (h.2 0) (coreInput o.1.1 o.1.2 o.2.1) (o.2.2 0) ∧
      ¬ ∃ w, x = some w ∧ opened d h o w
  rightBad h o y := checks d h.1 (shared d h).2 (fromPacket d o) ∧
    ¬ ∃ r, y = some r ∧ reads d h.1 (fromPacket d o) r
  combine _ := result d
  detect := report d
  sound := by
    intro h o x y pass miss
    by_cases a : ∃ w, x = some w ∧ opened d h o w
    · obtain ⟨w,rfl,auth⟩ := a
      by_cases b : ∃ r, y = some r ∧ reads d h.1 (fromPacket d o) r
      · obtain ⟨r,rfl,ok⟩ := b
        rcases compare d h o w r auth ok with yes|win
        · exact (miss ⟨_,rfl,yes⟩).elim
        · exact Or.inr (Or.inr win)
      · exact Or.inr (Or.inl ⟨pass.2,b⟩)
    · exact Or.inl ⟨pass.1,a⟩

variable {T : Type} (p : Writer d T)
    (l : Relay.Local d T) (r : Extract d (d.S₀ × T))

def lp (h : Params d) (t : T) := l () (h.2 0) (shared d h,t)
def rp (h : Params d) (t : T) := r () (shared d h) (h.2 0,t)

def familyProver : Clients d (d.S₀ × T) where
  coins := do
    let s ← d.core.setup
    let t ← p.coins
    pure (s,t)
  choose _ h st :=
    let o := p.choose () (atCore d h st.1) st.2
    ((h.1,o.1.1,o.2.1),fun j => o.2.2 j.succ)

def back (z : Unit × Common d × (d.S₀ × T) × Option (Witness d)) :=
  (atCore d z.2.1 z.2.2.1.1,z.2.2.1.2,z.2.2.2)

theorem leftLaw :
    Join.run d p (lp d l) =ᵈ Relay.restore d <$> (cd d).trial (pure ()) (localProver d p) l := by
  unfold Join.run
  refine ((first_law d).bind_left _).trans ?_
  simp only [Individual.Task.trial,localProver,map_eq_bind_pure_comp,bind_assoc,
    Function.comp_def,pure_bind,Relay.restore]
  exact EvalDistEq.rfl

theorem rightLaw :
    Join.run d p (rp d r) =ᵈ back d <$> (openedGame d).trial (pure ()) (familyProver d p) r := by
  unfold Join.run
  refine ((last_law d).bind_left _).trans ?_
  simp only [Individual.Task.trial,familyProver,map_eq_bind_pure_comp,bind_assoc,
    Function.comp_def,pure_bind,back]
  exact EvalDistEq.rfl

theorem coreFee : Join.loss d p (lp d l) (rule d).leftBad =
    (cd d).error (pure ()) (localProver d p) l := by
  rw [Join.loss,(leftLaw d p l).prEvent_eq,prEvent_map,Individual.Task.error]
  rfl

theorem familyFee : Join.loss d p (rp d r) (rule d).rightBad =
    (openedGame d).error (pure ()) (familyProver d p) r := by
  rw [Join.loss,(rightLaw d p r).prEvent_eq,prEvent_map,Individual.Task.error]
  apply prEvent_congr
  intro z
  exact ⟨fun h => ⟨⟨rfl,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family
