-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixBridge

/-! # Public conversion keeps both readers on one chosen packet -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Bridge

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Relay
variable (d : Description) (k : Core d)
local notation "D" => (install d k)
variable (f : Convert d k) {T : Type} (p : Writer (install d k) T)
    (r : Seeded (install d k) T) (e : Relay.Reader d (Relay.Tape d k r))

abbrev Joint := Common d × Relay.Tape d k r × d.S₀ × PrefixView.Answer d
def coupled : ProbComp (Joint d k r) := do
  let h ← common d
  let t ← Relay.tape d k p r
  let s ← d.core.setup
  let y ← e (atCore d h s) t
  pure (h,t,s,y)

def oldView (z : Joint d k r) : Relay.Trial d (Relay.Tape d k r) :=
  (atCore d z.1 z.2.2.1,z.2.1,z.2.2.2)
def coreView (z : Joint d k r) : CoreTrial D T :=
  let h := atCore D z.1 z.2.1.1
  let t := z.2.1.2.1
  (h,t,r.run h t z.2.1.2.2)
def fullView (z : Joint d k r) : Relay.Trial D T :=
  let x := coreView d k r z
  (x.1,x.2.1,join d k (p.choose () x.1 x.2.1).1.1 x.2.2 z.2.2.2)
def read : Relay.Reader D T :=
  fun h t => do
    let ξ ← r.coins
    let s ← d.core.setup
    let y ← e (previous d k h s) (h.2 0,t,ξ)
    pure (join d k (p.choose () h t).1.1 (r.run h t ξ) y)

theorem oldLaw :
    oldView d k r <$> coupled d k p r e =ᵈ Relay.audit d (Relay.prior d k f p r) e := by
  unfold Relay.audit
  refine EvalDistEq.trans ?_ ((last_law d).bind_left _).symm
  simp only [coupled,oldView,Relay.prior,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  refine EvalDistEq.bind_right (common d) fun h => ?_
  exact EvalDistEq.bind_bind_swap (Relay.tape d k p r) d.core.setup (fun t s => do
    let y ← e (atCore d h s) t
    pure (atCore d h s,t,y))

theorem coreLaw :
    coreView d k r <$> coupled d k p r e =ᵈ coreTrial D p r := by
  unfold coreTrial
  refine EvalDistEq.trans ?_ ((last_law D).bind_left _).symm
  simp only [coupled,Relay.tape,coreView,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  refine EvalDistEq.bind_right (common d) fun h => EvalDistEq.bind_right k.prove.setup fun s =>
    EvalDistEq.bind_right p.coins fun t => EvalDistEq.bind_right r.coins fun ξ => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const d.core.setup _)
  refine EvalDistEq.bind_right d.core.setup fun _ => ?_
  exact EvalDistEq.bind_const _ _

theorem jointLaw :
    fullView d k p r <$> coupled d k p r e =ᵈ Relay.audit D p (read d k p r e) := by
  unfold Relay.audit
  refine EvalDistEq.trans ?_ ((last_law D).bind_left _).symm
  simp only [coupled,Relay.tape,fullView,coreView,read,map_eq_bind_pure_comp,bind_assoc,
    pure_bind,Function.comp_def]
  rfl

def candidate (z : Joint d k r) : Option (OpeningPair d.F d.R) :=
  let x := coreView d k r z
  detect d k (p.choose () x.1 x.2.1).1.1 x.2.2 z.2.2.2
def binding : Composite.BindingProgram d.U d.F d.R := fun u => do
  let ss ← packages (Y := d.S) (fun j => (d.plugins j).setup)
  let t ← Relay.tape d k p r
  let s ← d.core.setup
  let y ← e (atCore d (u,ss) s) t
  pure (candidate d k p r ((u,ss),t,s,y))

theorem bindingLaw :
    (fun z => (z.1.1,candidate d k p r z)) <$> coupled d k p r e =
      Session.Visible.showWith d.c.setup (binding d k p r e) := by
  simp only [coupled,common,binding,Session.Visible.showWith,map_eq_bind_pure_comp,bind_assoc,
    pure_bind,Function.comp_def]

theorem cost (translate : Accepts d k f) (a : Relay.Local D T) (real : Realizes D r a) :
    Relay.fee D p (read d k p r e) ≤
      (cd D).error (pure ()) (localProver D p) a +
      (Relay.fee d (Relay.prior d k f p r) e +
        Pr{let z ← Session.Visible.showWith d.c.setup (binding d k p r e)}[Win d.c z.1 z.2]) := by
  rw [Relay.fee,← (jointLaw d k p r e).prEvent_eq,prEvent_map,← core_error D p r a real,
    ← (coreLaw d k p r e).prEvent_eq,prEvent_map,Relay.fee,
    ← (oldLaw d k f p r e).prEvent_eq,prEvent_map,← bindingLaw,prEvent_map]
  refine le_trans ?_ ((prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_or_le _ _ _)))
  refine prEvent_mono _ _ _ fun z miss => ?_
  let x := coreView d k r z
  exact alternatives d k f translate x.1 z.2.2.1 (p.choose () x.1 x.2.1)
    x.2.2 z.2.2.2 miss.1 miss.2

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Bridge
