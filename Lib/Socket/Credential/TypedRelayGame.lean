-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedAcceptedProjection

/-! # A reader retaining the openings of a chosen typed presentation

The only addition to the scored return is the opening tape. Forgetting
it gives the witness of the ordinary typed knowledge game. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay

open Independent OracleComp OracleSpec ENNReal
open Issue

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (d : Description)

abbrev Writer (T : Type) := Individual.Prover Unit (Params d) (Stmt d × d.PK) (Output d) T
abbrev Reader (T : Type) := Params d → T → ProbComp (PrefixView.Answer d)
abbrev Trial (T : Type) := Params d × T × PrefixView.Answer d

variable {T : Type} (p : Writer d T) (e : Reader d T)

def audit : ProbComp (Trial d T) := do
  let h ← Issue.setup d
  let t ← p.coins
  let y ← e h t
  pure (h,t,y)

def missed (z : Trial d T) : Prop :=
  let o := p.choose () z.1 z.2.1
  d.task.check () z.1 o.1 o.2 ∧ ¬ ∃ w, z.2.2 = some w ∧ valid d z.1 o w

noncomputable def fee : ℝ≥0∞ := Pr{let z ← audit d p e}[missed d p z]

def forget : Description.Reader d T :=
  fun _ h t => Option.map (bare d) <$> e h t

theorem marginal :
    (fun z => (z.1,z.2.1,p.choose () z.1 z.2.1)) <$> audit d p e =ᵈ
      (do let h ← Issue.setup d
          let t ← p.coins
          pure (h,t,p.choose () h t)) := by
  simp only [audit,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ => ?_
  exact EvalDistEq.bind_const _ _

theorem forget_trial :
    d.task.trial (pure ()) p (forget d e) =
      (fun z => ((),z.1,z.2.1,z.2.2.map (bare d))) <$> audit d p e := by
  simp only [Individual.Task.trial,pure_bind,forget,bind_map_left,audit,map_bind,map_pure]
  rfl

theorem forget_error :
    d.task.error (pure ()) p (forget d e) ≤ fee d p e := by
  rw [Individual.Task.error,forget_trial,prEvent_map,fee]
  refine prEvent_mono _ _ _ ?_
  intro z h
  refine ⟨h.1,?_⟩
  rintro ⟨w,ok,good⟩
  exact h.2 ⟨bare d w,congrArg (Option.map (bare d)) ok,good.1⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay
