-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilyProject

/-! Extend a jointly certified family. The old certificate need not factor
into one reader per position. No credential proof or binding charge occurs. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment.Batch
open Independent OracleComp OracleSpec ENNReal MeasureTheory Issue
open Exchange.Relay Exchange.Family
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

variable (d : Description) (e : Extra d)
local notation "D" => (install d e)
local notation "Z" => (0 : Fin (d.P+1))

theorem restore (h : Common D) :
    grow d e (keep d e h) (h.2 Z) = h := by
  refine Prod.ext rfl ?_
  funext i
  change Fin (d.P+1) at i
  cases i using Fin.cases <;> rfl

def merge (a : Exchange.Family.Witness d) (b : Reading d e) :
    Exchange.Family.Witness D := Fin.cons (α := fun i => Exchange.Family.Evidence D i) b a

variable {T : Type} (p : Clients (install d e) T)
    (l : Extract d (e.S × T)) (r : NewRead d e T)

def combined : Extract D T := fun _ h t => do
  let a ← l () (keep d e h) (h.2 Z,t)
  let b ← r () (h.2 Z) (keep d e h,t)
  pure (a.bind fun x => b.map (merge d e x))

def total (z : Row d e T) :=
  ((),z.1,z.2.1,z.2.2.1.bind fun x => z.2.2.2.map (merge d e x))

theorem trial :
    (openedGame D).trial (pure ()) p (combined d e l r) = total d e <$> both d e p l r := by
  simp only [Individual.Task.trial,openedGame,combined,total,both,map_eq_bind_pure_comp,
    bind_assoc,pure_bind,Function.comp_def]

theorem split (z : Row d e T) (miss : (openedGame D).bad p (total d e z)) :
    (openedGame d).bad (old d e p) (left d e z) ∨
    (nativeGame d e).bad (fresh d e p) (right d e z) := by
  simp only [Individual.Task.bad,old,fresh,left,right,restore]
  let o := p.choose () z.1 z.2.1
  obtain ⟨⟨agree,pass⟩,fail⟩ := miss
  by_cases a : ∃ w, z.2.2.1 = some w ∧
      (openedGame d).relation () (o.1.1,prior d e o.1.2.1,o.1.2.2) w
  · right
    refine ⟨pass Z,?_⟩
    rintro ⟨v,hv,good⟩
    obtain ⟨w,hw,h⟩ := a
    refine fail ⟨merge d e w v,?_,?_⟩
    · simp only [total,hw,hv,Option.bind_some]; rfl
    · intro i
      change Fin (d.P+1) at i
      cases i using Fin.cases with
      | zero => rw [agree]; exact good
      | succ j => exact h j
  · exact Or.inl ⟨⟨agree,fun j => pass j.succ⟩,a⟩

theorem error :
    (openedGame D).error (pure ()) p (combined d e l r) ≤
      (openedGame d).error (pure ()) (old d e p) l +
      (nativeGame d e).error (pure ()) (fresh d e p) r := by
  erw [Individual.Task.error,trial,prEvent_map,Individual.Task.error,
    ← (oldLaw d e p l r).prEvent_eq,prEvent_map,Individual.Task.error,
    ← (newLaw d e p l r).prEvent_eq,prEvent_map]
  exact (prEvent_mono _ _ _ (split d e p)).trans (prEvent_or_le _ _ _)

def rules (a : Exchange.Family.Admissible d) (b : ExtraRules d e) :
    Exchange.Family.Admissible D where
  prover _ q := a.prover _ (old d e q) ∧ b.prover _ (fresh d e q)
  reader _ q f := ∃ x y, a.reader _ (old d e q) x ∧ b.reader _ (fresh d e q) y ∧
    f = combined d e x y

theorem extend (a : Exchange.Family.Admissible d) (b : ExtraRules d e) (η δ : ℝ≥0∞)
    (keepOld : (openedGame d).Knowledge (pure ()) a η)
    (addNew : (nativeGame d e).Knowledge (pure ()) b δ) :
    (openedGame D).Knowledge (pure ()) (rules d e a b) (η + δ) := by
  intro T q h
  obtain ⟨x,hx,ex⟩ := keepOld _ _ h.1
  obtain ⟨y,hy,ey⟩ := addNew _ _ h.2
  exact ⟨_,⟨x,y,hx,hy,rfl⟩,(error d e q x y).trans (add_le_add ex ey)⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment.Batch
