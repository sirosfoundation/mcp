-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedRelayGame

/-! # The replacement core reader and the projected challenge

The local game samples the core's public parameter. Its prover samples
the other public parameters and the original prover tape. To reuse a
randomized reader inside a deterministic choice of packet, require an
implementation on an independent seed with the same conditional law. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay

open Independent OracleComp OracleSpec ENNReal
open Issue

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (d : Description)

abbrev Common := d.U × Parameters d.S

def common : ProbComp (Common d) := do
  let u ← d.c.setup
  let rest ← packages (Y := d.S) (fun j => (d.plugins j).setup)
  pure (u,rest)

def atCore (h : Common d) (s : d.S₀) : Params d :=
  (h.1,Fin.cons (α := Slots d.S₀ d.S) s h.2)

def shared (h : Params d) : Common d := (h.1,fun j => h.2 j.succ)

theorem first_law :
    Issue.setup d =ᵈ (do let s ← d.core.setup
                         let h ← common d
                         pure (atCore d h s)) := by
  simp only [Issue.setup,publicSetup,common,bind_assoc,pure_bind]
  exact EvalDistEq.bind_bind_swap d.c.setup d.core.setup (fun u s => do
    let rest ← packages (Y := d.S) (fun j => (d.plugins j).setup)
    pure (atCore d (u,rest) s))

theorem last_law :
    Issue.setup d =ᵈ (do let h ← common d
                         let s ← d.core.setup
                         pure (atCore d h s)) :=
  (first_law d).trans
    (EvalDistEq.bind_bind_swap d.core.setup (common d) (fun s h => pure (atCore d h s)))

abbrev cd := (coreSystem d.c d.verify d.core).task.single d.core.setup

abbrev Local (T : Type) := Individual.Extractor Unit d.S₀ (Common d × T) (Cred d)

structure Seeded (T : Type) where
  Seed : Type
  coins : ProbComp Seed
  run : Params d → T → Seed → Option (Cred d)

variable {T : Type} (p : Writer d T)

def localProver : Individual.Prover Unit d.S₀
    (d.U × CoreStatement d.F d.G d.Context d.PK d.L d.N) d.Y₀ (Common d × T) where
  coins := do
    let h ← common d
    let t ← p.coins
    pure (h,t)
  choose _ s ht :=
    let o := p.choose () (atCore d ht.1 s) ht.2
    ((ht.1.1,coreInput o.1.1 o.1.2 o.2.1),o.2.2 0)

variable (r : Seeded d T) (e : Local d T)

def Realizes : Prop :=
  ∀ h t, r.run h t <$> r.coins =ᵈ e () (h.2 0) (shared d h,t)

abbrev CoreTrial (T : Type) := Params d × T × Option (Cred d)

def coreTrial : ProbComp (CoreTrial d T) := do
  let h ← Issue.setup d
  let t ← p.coins
  let ξ ← r.coins
  pure (h,t,r.run h t ξ)

def coreMiss (z : CoreTrial d T) : Prop :=
  let o := p.choose () z.1 z.2.1
  d.core.check z.1.1 (z.1.2 0) (coreInput o.1.1 o.1.2 o.2.1) (o.2.2 0) ∧
    ¬ ∃ w, z.2.2 = some w ∧ opened d z.1 o w

def restore (z : Unit × d.S₀ × (Common d × T) × Option (Cred d)) : CoreTrial d T :=
  (atCore d z.2.2.1.1 z.2.1,z.2.2.1.2,z.2.2.2)

theorem core_law (real : Realizes d r e) :
    coreTrial d p r =ᵈ restore d <$> (cd d).trial (pure ()) (localProver d p) e := by
  unfold coreTrial
  refine ((first_law d).bind_left _).trans ?_
  simp only [Individual.Task.trial,localProver,map_eq_bind_pure_comp,bind_assoc,
    Function.comp_def,pure_bind,restore]
  refine EvalDistEq.bind_right d.core.setup fun s =>
    EvalDistEq.bind_right (common d) fun h => EvalDistEq.bind_right p.coins fun t => ?_
  have H := (real (atCore d h s) t).map (fun y => (atCore d h s,t,y))
  simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def] at H
  exact H

theorem core_error (real : Realizes d r e) :
    Pr{let z ← coreTrial d p r}[coreMiss d p z] =
      (cd d).error (pure ()) (localProver d p) e := by
  rw [(core_law d p r e real).prEvent_eq,prEvent_map,Individual.Task.error]
  rfl

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay
