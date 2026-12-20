-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilyQualification

/-! Project an extended predicate-only game onto one old, possibly joint
game and one native challenge. The old reader can correlate all its returns. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment.Batch
open Independent OracleComp OracleSpec ENNReal MeasureTheory Issue
open Exchange.Relay Exchange.Family
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

variable (d : Description) (e : Extra d)
local notation "D" => (install d e)
local notation "Z" => (0 : Fin (d.P+1))

def grow (h : Common d) (s : e.S) : Common D :=
  (h.1,Fin.cons (α := Slots e.S d.S) s h.2)

def keep (h : Common D) : Common d := (h.1,fun j => h.2 j.succ)

theorem shrink (h : Common d) (s : e.S) : keep d e (grow d e h s) = h := by
  rfl

theorem draw :
    common D =ᵈ (do let h ← common d
                     let s ← e.alg.setup
                     pure (grow d e h s)) := by
  simp only [common,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right d.c.setup fun u => ?_
  let ps := packages (Y := d.S) (fun j => (d.plugins j).setup)
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap e.alg.setup ps (fun s y =>
    pure (grow d e (u,y) s)))
  change (do let ys ← (do let s ← e.alg.setup; Fin.cons (α := Slots e.S d.S) s <$> ps)
             pure (u,ys) : ProbComp (Common D)) =ᵈ _
  simp only [bind_assoc]
  refine EvalDistEq.bind_right e.alg.setup fun s => ?_
  erw [bind_map_left]
  exact EvalDistEq.rfl

variable {T : Type} (p : Clients (install d e) T)

def old : Clients d (e.S × T) where
  coins := do
    let s ← e.alg.setup
    let t ← p.coins
    pure (s,t)
  choose _ h st :=
    let z := p.choose () (grow d e h st.1) st.2
    ((z.1.1,prior d e z.1.2.1,z.1.2.2),fun j => z.2 j.succ)

def fresh : Individual.Prover Unit e.S
    (d.U × PredicateStatement d.G d.Context e.Public d.L d.N e.width) e.Y (Common d × T) where
  coins := do
    let h ← common d
    let t ← p.coins
    pure (h,t)
  choose _ s ht :=
    let z := p.choose () (grow d e ht.1 s) ht.2
    ((ht.1.1,predicateInput z.1.2.1 Z z.1.2.2),z.2 Z)

abbrev NewRead (T : Type) := Individual.Extractor Unit e.S (Common d × T) (Reading d e)
variable (l : Extract d (e.S × T)) (r : NewRead d e T)

abbrev Row (T : Type) := Common D × T × Option (Exchange.Family.Witness d) × Option (Reading d e)

def both : ProbComp (Row d e T) := do
  let h ← common D
  let t ← p.coins
  let a ← l () (keep d e h) (h.2 Z,t)
  let b ← r () (h.2 Z) (keep d e h,t)
  pure (h,t,a,b)

def left (z : Row d e T) :=
  ((),keep d e z.1,(z.1.2 Z,z.2.1),z.2.2.1)
def right (z : Row d e T) :=
  ((),z.1.2 Z,(keep d e z.1,z.2.1),z.2.2.2)

theorem oldLaw :
    left d e <$> both d e p l r =ᵈ
      (openedGame d).trial (pure ()) (old d e p) l := by
  rw [both,map_bind]
  refine ((draw d e).bind_left _).trans ?_
  change _ =ᵈ (do
    let h ← common d
    let st ← (old d e p).coins
    let w ← l () h st
    pure ((),h,st,w) : ProbComp (Unit × Common d × (e.S × T) × Option (Exchange.Family.Witness d)))
  simp only [old,left,bind_assoc,pure_bind,
    map_bind,map_pure,shrink]
  refine EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
    EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ => ?_
  exact EvalDistEq.bind_const _ _

theorem newLaw :
    right d e <$> both d e p l r =ᵈ
      (nativeGame d e).trial (pure ()) (fresh d e p) r := by
  rw [both,map_bind]
  have rev := (draw d e).trans (EvalDistEq.bind_bind_swap _ _
    (fun h s => pure (grow d e h s)))
  refine (rev.bind_left _).trans ?_
  change _ =ᵈ (do
    let s ← e.alg.setup
    let ht ← (fresh d e p).coins
    let w ← r () s ht
    pure ((),s,ht,w) : ProbComp (Unit × e.S × (Common d × T) × Option (Reading d e)))
  simp only [fresh,right,bind_assoc,pure_bind,map_bind,map_pure,shrink]
  refine EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
    EvalDistEq.bind_right _ fun _ => ?_
  exact EvalDistEq.bind_const _ _

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment.Batch
