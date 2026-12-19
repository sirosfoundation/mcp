-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixExtraRule
import Socket.Credential.MatrixIssuer

/-! # Exact costs on the retained game and the new local challenge -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Relay
variable (d : Description) (e : Extra d)
local notation "D" => (install d e)
abbrev nativeGame := (extraSystem d e).task.single e.alg.setup
abbrev LocalRead (T : Type) := Individual.Extractor Unit e.S (Params d × T) (Reading d e)
variable {T : Type} (p : Writer (install d e) T)
    (l : Exchange.Relay.Reader d (e.S × T)) (r : LocalRead d e T)

def previous : Writer d (e.S × T) where
  coins := do
    let a ← e.alg.setup
    let t ← p.coins
    pure (a,t)
  choose _ h st := dropPacket d e (p.choose () (expand d e h st.1) st.2)

def nextClient : Individual.Prover Unit e.S
    (d.U × PredicateStatement d.G d.Context e.Public d.L d.N e.width) e.Y (Params d × T) where
  coins := do
    let h ← Issue.setup d
    let t ← p.coins
    pure (h,t)
  choose _ s ht :=
    let o := p.choose () (expand d e ht.1 s) ht.2
    let j : Fin (d.P+1) := 0
    ((ht.1.1,predicateInput o.1.1 j o.2.1),o.2.2 j.succ)

def oldRead (h : Params D) (t : T) :=
  l (dropParams d e h) (h.2 (0 : Fin (d.P+1)).succ,t)
def nextRead (h : Params D) (t : T) :=
  r () (h.2 (0 : Fin (d.P+1)).succ) (dropParams d e h,t)

def backOld (z : Exchange.Relay.Trial d (e.S × T)) :=
  (expand d e z.1 z.2.1.1,z.2.1.2,z.2.2)
def backNew (z : Unit × e.S × (Params d × T) × Option (Reading d e)) :=
  (expand d e z.2.2.1.1 z.2.1,z.2.2.1.2,z.2.2.2)

theorem retainedLaw :
    Exchange.Join.run D p (oldRead d e l) =ᵈ backOld d e <$>
      Exchange.Relay.audit d (previous d e p) l := by
  unfold Exchange.Join.run
  refine ((oldFirst d e).bind_left _).trans ?_
  simp only [Exchange.Relay.audit,previous,backOld,oldRead,shrink,
    map_eq_bind_pure_comp,bind_assoc,Function.comp_def,pure_bind]
  exact EvalDistEq.rfl

theorem newLaw :
    Exchange.Join.run D p (nextRead d e r) =ᵈ backNew d e <$>
      (nativeGame d e).trial (pure ()) (nextClient d e p) r := by
  unfold Exchange.Join.run
  refine ((extraFirst d e).bind_left _).trans ?_
  change _ =ᵈ backNew d e <$> (do
    let s ← e.alg.setup
    let ht ← (nextClient d e p).coins
    let w ← r () s ht
    pure ((),s,ht,w) : ProbComp (Unit × e.S × (Params d × T) × Option (Reading d e)))
  simp only [backNew,nextClient,nextRead,shrink,bind_assoc,pure_bind,
    Function.comp_def,map_eq_bind_pure_comp]
  exact EvalDistEq.rfl

theorem retainedFee :
    Exchange.Join.loss D p (oldRead d e l) (rule d e).leftBad =
      Exchange.Relay.fee d (previous d e p) l := by
  rw [Exchange.Join.loss,(retainedLaw d e p l).prEvent_eq,prEvent_map,Exchange.Relay.fee]
  apply prEvent_congr
  intro z
  change (d.task.check () (dropParams d e (expand d e z.1 z.2.1.1))
      ((previous d e p).choose () z.1 z.2.1).1 ((previous d e p).choose () z.1 z.2.1).2 ∧
    ¬ ∃ w, z.2.2 = some w ∧ valid d (dropParams d e (expand d e z.1 z.2.1.1))
      ((previous d e p).choose () z.1 z.2.1) w) ↔ _
  rw [shrink]
  rfl

theorem nextFee :
    Exchange.Join.loss D p (nextRead d e r) (rule d e).rightBad =
      (nativeGame d e).error (pure ()) (nextClient d e p) r := by
  erw [Exchange.Join.loss,(newLaw d e p r).prEvent_eq,prEvent_map,Individual.Task.error]
  rfl

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
