-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixFamilyGame
import Socket.Credential.IndependentCompleteness

/-! # Challenge one real predicate while retaining every other public parameter -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Relay
variable (d : Description)
abbrev Evidence (j : Fin d.P) := EvidenceAt d.F d.R (d.Aux j) (d.width j)
abbrev ContextAt (j : Fin d.P) := d.U × Others d.S j
abbrev InputAt (j : Fin d.P) := PredicateStatement d.G d.Context (d.Public j) d.L d.N (d.width j)
abbrev native (j : Fin d.P) := (pluginSystems d.c d.phi d.plugins j).task
abbrev challenge (j : Fin d.P) := (native d j).single (d.plugins j).setup
def aux (j : Fin d.P) := Independent.auxiliary d.c.setup
  (S := d.S) (fun _ i => (d.plugins i).setup) j

variable {T : Type} (p : Clients d T)
abbrev ReadAt (j : Fin d.P) (T : Type) :=
  Individual.Extractor Unit (d.S j) (ContextAt d j × T) (Evidence d j)
def portion (j : Fin d.P) : Individual.Prover (ContextAt d j) (d.S j) (InputAt d j) (d.Y j) T where
  coins := p.coins
  choose v s t :=
    let o := p.choose () (v.1,insertAt j v.2 s) t
    (predicateInput o.1.2.1 j o.1.2.2,o.2 j)
def localClient (j : Fin d.P) :=
  Individual.Task.combined (aux d j) Prod.fst (portion d p j)

def useAt (j : Fin d.P) (r : ReadAt d j T) (h : Common d) (t : T) :=
  r () (h.2 j) ((h.1,omitAt j h.2),t)

def region (j : Fin d.P) (r : ReadAt d j T) : ProbComp (Common d × T × Option (Evidence d j)) := do
  let h ← common d
  let t ← p.coins
  let a ← useAt d j r h t
  pure (h,t,a)

def backAt (j : Fin d.P) (z : ContextAt d j × d.S j × T × Option (Evidence d j)) :=
  ((z.1.1,insertAt j z.1.2 z.2.1),z.2.2)

theorem restoreAt (j : Fin d.P) :
    common d =ᵈ (do let v ← aux d j
                    let a ← (d.plugins j).setup
                    pure (v.1,insertAt j v.2 a)) := by
  have H := (Independent.restore d.c.setup (S := d.S)
    (fun _ i => (d.plugins i).setup) j).symm
  simp only [map_eq_bind_pure_comp,Function.comp_def] at H
  exact H

theorem regionLaw (j : Fin d.P) (r : ReadAt d j T) :
    region d p j r =ᵈ backAt d j <$>
      ((native d j).along (Prod.fst : ContextAt d j → d.U)).trial (aux d j)
        (portion d p j) (Individual.Task.unpack r) := by
  unfold region
  refine ((restoreAt d j).bind_left _).trans ?_
  simp only [Individual.Task.trial,Individual.Task.unpack,portion,backAt,useAt,omit_insert,
    givenAt,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  simp only [Individual.Task.along,native,Method.task,id_map]
  exact EvalDistEq.rfl

def badAt (j : Fin d.P) (z : Common d × T × Option (Evidence d j)) : Prop :=
  let o := p.choose () z.1 z.2.1
  let x := predicateInput o.1.2.1 j o.1.2.2
  (native d j).check z.1.1 (z.1.2 j) x (o.2 j) ∧
    ¬ ∃ w, z.2.2 = some w ∧ (native d j).relation z.1.1 x w

theorem exactCharge (j : Fin d.P) (r : ReadAt d j T) :
    Pr{let z ← region d p j r}[badAt d p j z] =
      (challenge d j).error (pure ()) (localClient d p j) r := by
  erw [← Individual.Task.local_error (aux d j) Prod.fst (portion d p j) (native d j)
    (d.plugins j).setup r (fun x => (pluginSystems d.c d.phi d.plugins j).proof.independent x.1)]
  rw [(regionLaw d p j r).prEvent_eq,prEvent_map,Individual.Task.error]
  apply prEvent_congr
  intro z
  simp only [badAt,backAt,givenAt]
  rfl

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family
