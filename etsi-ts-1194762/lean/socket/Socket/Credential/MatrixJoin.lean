-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedRelayIssuance

/-! # Joint recovery from two readers on one chosen packet -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Join

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Relay

variable (d : Description) (X Y : Type)

/-- The two failure predicates are measured in their own projections.
The only extra report allowed here is a publicly tested binding pair. -/
structure Rule where
  leftBad : Params d → Relay.Packet d → X → Prop
  rightBad : Params d → Relay.Packet d → Y → Prop
  combine : Stmt d → X → Y → PrefixView.Answer d
  detect : Stmt d → X → Y → Option (OpeningPair d.F d.R)
  sound : ∀ h o x y, d.task.check () h o.1 o.2 →
    (¬ ∃ w, combine o.1.1 x y = some w ∧ valid d h o w) →
    leftBad h o x ∨ rightBad h o y ∨ Win d.c h.1 (detect o.1.1 x y)

variable {X Y} (J : Rule d X Y) {T : Type} (p : Writer d T)
    (l : Params d → T → ProbComp X) (r : Params d → T → ProbComp Y)

def run {B : Type} (e : Params d → T → ProbComp B) : ProbComp (Params d × T × B) := do
  let h ← Issue.setup d
  let t ← p.coins
  let b ← e h t
  pure (h,t,b)

noncomputable def loss {B : Type} (e : Params d → T → ProbComp B)
    (bad : Params d → Relay.Packet d → B → Prop) :=
  Pr{let z ← run d p e}[bad z.1 (p.choose () z.1 z.2.1) z.2.2]

def pair (h : Params d) (t : T) : ProbComp (X × Y) := do
  let x ← l h t
  Prod.mk x <$> r h t

def reader : Relay.Reader d T := fun h t =>
  (fun b => J.combine (p.choose () h t).1.1 b.1 b.2) <$> pair d l r h t

def client : Composite.BindingProgram d.U d.F d.R := fun u => do
  let s ← d.core.setup
  let ys ← packages (Y := d.S) (fun i => (d.plugins i).setup)
  let h := atCore d (u,ys) s
  let t ← p.coins
  let a ← pair d l r h t
  pure (J.detect (p.choose () h t).1.1 a.1 a.2)

noncomputable def charge :=
  Pr{let z ← Session.Visible.showWith d.c.setup (client d J p l r)}[Win d.c z.1 z.2]

theorem bindingLaw :
    (fun z => (z.1.1,J.detect (p.choose () z.1 z.2.1).1.1 z.2.2.1 z.2.2.2)) <$>
      run d p (pair d l r) =
    Session.Visible.showWith d.c.setup (client d J p l r) := by
  simp only [run,Issue.setup,publicSetup,client,atCore,Session.Visible.showWith,
    map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]

theorem joinedLaw :
    (fun z => (z.1,z.2.1,J.combine (p.choose () z.1 z.2.1).1.1 z.2.2.1 z.2.2.2)) <$>
      run d p (pair d l r) = Relay.audit d p (reader d J p l r) := by
  simp only [run,Relay.audit,reader,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]

theorem first :
    (fun z => (z.1,z.2.1,z.2.2.1)) <$> run d p (pair d l r) =ᵈ run d p l := by
  simp only [run,pair,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
    EvalDistEq.bind_right _ fun _ => ?_
  exact EvalDistEq.bind_const _ _

theorem second :
    (fun z => (z.1,z.2.1,z.2.2.2)) <$> run d p (pair d l r) =ᵈ run d p r := by
  simp only [run,pair,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ => ?_
  exact EvalDistEq.bind_const _ _

theorem bound :
    Relay.fee d p (reader d J p l r) ≤ loss d p l J.leftBad +
      (loss d p r J.rightBad + charge d J p l r) := by
  rw [Relay.fee,← joinedLaw,prEvent_map,loss,← (first d p l r).prEvent_eq,prEvent_map,
      loss,← (second d p l r).prEvent_eq,prEvent_map,charge,← bindingLaw,prEvent_map]
  refine le_trans ?_ ((prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_or_le _ _ _)))
  exact prEvent_mono _ _ _ (fun z hz =>
    J.sound z.1 (p.choose () z.1 z.2.1) z.2.2.1 z.2.2.2 hz.1 hz.2)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Join
