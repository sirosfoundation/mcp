-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixProjection

/-! # One family guarantee from the native predicate contracts -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Relay
variable (d : Description)
abbrev Responses := (j : Fin d.P) → Option (Evidence d j)
def collect (r : Responses d) : Option (Witness d) :=
  if g : ∀ j, (r j).isSome then some (fun j => (r j).get (g j)) else none

variable {T : Type} (p : Clients d T) (r : ∀ j, ReadAt d j T)
def readAll (h : Common d) (t : T) : ProbComp (Responses d) :=
  packages (Y := fun j => Option (Evidence d j)) (fun j => useAt d j (r j) h t)

def wholeReader : Extract d T := fun _ h t => collect d <$> readAll d r h t

abbrev Batch (T : Type) := Common d × T × Responses d
def batch : ProbComp (Batch d T) := do
  let h ← common d
  let t ← p.coins
  let v ← readAll d r h t
  pure (h,t,v)

def release (z : Batch d T) := ((),z.1,z.2.1,collect d z.2.2)
def part (j : Fin d.P) (z : Batch d T) := (z.1,z.2.1,z.2.2 j)
theorem trial_eq :
    (openedGame d).trial (pure ()) p (wholeReader d r) = release d <$> batch d p r := by
  simp only [Individual.Task.trial,batch,release,wholeReader,pure_bind,bind_map_left,map_bind,map_pure]
  rfl

theorem project_eq (j : Fin d.P) :
    part d j <$> batch d p r =ᵈ region d p j (r j) := by
  simp only [part,batch,region,map_bind,map_pure]
  refine EvalDistEq.bind_right _ fun h => EvalDistEq.bind_right _ fun t => ?_
  have E := (packages_marginal (Y := fun i => Option (Evidence d i))
    (fun i => useAt d i (r i) h t) j).map (fun a => (h,t,a))
  simpa only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def,readAll] using E

theorem delivered (z : Batch d T)
    (pass : (openedGame d).check () z.1 (p.choose () z.1 z.2.1).1 (p.choose () z.1 z.2.1).2)
    (ok : ∀ j, ¬ badAt d p j (part d j z)) :
    ∃ w, collect d z.2.2 = some w ∧
      (openedGame d).relation () (p.choose () z.1 z.2.1).1 w := by
  let o := p.choose () z.1 z.2.1
  have E (j : Fin d.P) : ∃ w, z.2.2 j = some w ∧
      (native d j).relation z.1.1 (predicateInput o.1.2.1 j o.1.2.2) w := by
    by_contra no
    exact ok j ⟨pass.2 j,no⟩
  have g : ∀ j, (z.2.2 j).isSome := by
    intro j
    obtain ⟨w,eq,_⟩ := E j
    rw [eq]
    rfl
  refine ⟨fun j => (z.2.2 j).get (g j),dite_eq_left g,?_⟩
  intro j
  change (native d j).relation o.1.1 (predicateInput o.1.2.1 j o.1.2.2) ((z.2.2 j).get (g j))
  have ineq : o.1.1 = z.1.1 := pass.1
  rw [ineq]
  obtain ⟨w,eq,valid⟩ := E j
  have H := (Option.get_of_eq_some (g j) eq)
  exact H.symm ▸ valid

theorem combine :
    (openedGame d).error (pure ()) p (wholeReader d r) ≤
      ∑ j, (challenge d j).error (pure ()) (localClient d p j) (r j) := by
  rw [Individual.Task.error,trial_eq,prEvent_map]
  refine le_trans (b := Pr{let z ← batch d p r}[∃ j, badAt d p j (part d j z)]) ?_ ?_
  · refine prEvent_mono _ _ _ fun z miss => ?_
    by_contra! h
    exact miss.2 (delivered d p z miss.1 h)
  · refine (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← exactCharge,← (project_eq d p r j).prEvent_eq,prEvent_map]

/-- Compute the family program classes from exactly the individual eligibility rules. -/
def assembled (a : RulesFor d) : Admissible d where
  prover _ q := ∀ j, (a j).prover _ (localClient d q j)
  reader T q f := ∃ e : ∀ j, ReadAt d j T,
    (∀ j, (a j).reader _ (localClient d q j) (e j)) ∧ f = wholeReader d e

theorem certify (a : RulesFor d) (ε : Fin d.P → ℝ≥0∞)
    (nativeGames : PredicateKnowledge d a ε) :
    (openedGame d).Knowledge (pure ()) (assembled d a) (∑ j, ε j) := by
  intro T q eligible
  have one (j : Fin d.P) : ∃ f : ReadAt d j T,
      (a j).reader _ (localClient d q j) f ∧
      (challenge d j).error (pure ()) (localClient d q j) f ≤ ε j :=
    nativeGames j _ (localClient d q j) (eligible j)
  choose e he using one
  exact ⟨wholeReader d e,⟨e,fun j => (he j).1,rfl⟩,
    (combine d q e).trans (Finset.sum_le_sum fun j _ => (he j).2)⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family
