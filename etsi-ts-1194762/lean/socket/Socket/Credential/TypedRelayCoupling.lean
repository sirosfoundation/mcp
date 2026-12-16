-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedRelayCore

/-! # Coupling the two reader trials

The old prover receives a genuine old setup. On its tape it carries
the replacement public parameter, the actual prover coins and one
seed for the local reader. The new reader can generate the old core
parameter itself. Both games use the same public commitment parameters,
predicate parameters and prover choices, including failed returns. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay

open Independent OracleComp OracleSpec ENNReal
open Issue

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (d : Description) (k : Core d)
local notation "new" => (install d k)

variable (f : Convert d k) {T : Type} (p : Writer (install d k) T)
    (r : Seeded (install d k) T)

abbrev Tape := k.S × T × r.Seed

def tape : ProbComp (Tape d k r) := do
  let t ← k.prove.setup
  let a ← p.coins
  let ξ ← r.coins
  pure (t,a,ξ)

def prior : Writer d (Tape d k r) where
  coins := tape d k p r
  choose _ h t :=
    let b := atCore new (shared d h) t.1
    project d k f b (h.2 0) (p.choose () b t.2.1) (r.run b t.2.1 t.2.2)

variable (e : d.Reader (Tape d k r))

def joined : Reader new T :=
  fun h t => do
    let ξ ← r.coins
    let s ← d.core.setup
    let y ← e () (previous d k h s) (h.2 0,t,ξ)
    pure (assemble d k (r.run h t ξ) y)

abbrev Joint := Common d × Tape d k r × d.S₀ × Option (Witness d)

def coupled : ProbComp (Joint d k r) := do
  let h ← common d
  let t ← tape d k p r
  let s ← d.core.setup
  let y ← e () (atCore d h s) t
  pure (h,t,s,y)

def oldView (z : Joint d k r) : Unit × Params d × Tape d k r × Option (Witness d) :=
  ((),atCore d z.1 z.2.2.1,z.2.1,z.2.2.2)

def coreView (z : Joint d k r) : CoreTrial new T :=
  let h := atCore new z.1 z.2.1.1
  let t := z.2.1.2.1
  (h,t,r.run h t z.2.1.2.2)

def fullView (z : Joint d k r) : Trial new T :=
  let x := coreView d k r z
  (x.1,x.2.1,assemble d k x.2.2 z.2.2.2)

theorem old_law :
    oldView d k r <$> coupled d k p r e =ᵈ
      d.task.trial (pure ()) (prior d k f p r) e := by
  simp only [Individual.Task.trial,pure_bind,prior]
  refine EvalDistEq.trans ?_ ((last_law d).bind_left _).symm
  simp only [coupled,oldView,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  refine EvalDistEq.bind_right (common d) fun h => ?_
  exact EvalDistEq.bind_bind_swap (tape d k p r) d.core.setup (fun t s => do
    let y ← e () (atCore d h s) t
    pure ((),atCore d h s,t,y))

theorem core_marginal :
    coreView d k r <$> coupled d k p r e =ᵈ coreTrial new p r := by
  unfold coreTrial
  refine EvalDistEq.trans ?_ ((last_law new).bind_left _).symm
  simp only [coupled,tape,coreView,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  refine EvalDistEq.bind_right (common d) fun h => EvalDistEq.bind_right k.prove.setup fun s =>
    EvalDistEq.bind_right p.coins fun t => EvalDistEq.bind_right r.coins fun ξ => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const d.core.setup _)
  refine EvalDistEq.bind_right d.core.setup fun _ => ?_
  exact EvalDistEq.bind_const _ _

theorem joint_law :
    fullView d k r <$> coupled d k p r e =ᵈ audit new p (joined d k r e) := by
  unfold audit
  refine EvalDistEq.trans ?_ ((last_law new).bind_left _).symm
  simp only [coupled,tape,fullView,coreView,joined,map_eq_bind_pure_comp,bind_assoc,
    pure_bind,Function.comp_def]
  rfl

theorem failure (agree : Compatible d k f) (z : Joint d k r)
    (miss : missed new p (fullView d k r z)) :
    coreMiss new p (coreView d k r z) ∨
      d.task.bad (prior d k f p r) (oldView d k r z) := by
  let x := coreView d k r z
  exact alternatives d k f agree x.1 z.2.2.1 (p.choose () x.1 x.2.1)
    x.2.2 z.2.2.2 miss.1 miss.2

/-- Two actual errors, with no conditioning on success in either game. -/
theorem cost (agree : Compatible d k f) (a : Local new T) (real : Realizes new r a) :
    fee new p (joined d k r e) ≤
      (cd new).error (pure ()) (localProver new p) a +
      d.task.error (pure ()) (prior d k f p r) e := by
  rw [fee,← (joint_law d k p r e).prEvent_eq,prEvent_map,← core_error new p r a real,
    ← (core_marginal d k p r e).prEvent_eq,prEvent_map,Individual.Task.error,
    ← (old_law d k f p r e).prEvent_eq,prEvent_map]
  exact (prEvent_mono _ _ _ (failure d k f p r agree)).trans (prEvent_or_le _ _ _)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay
