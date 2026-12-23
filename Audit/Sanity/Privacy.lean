import Audit.Sanity.OracleTests
open CredProofs CredProofs.Model CredProofs.Paper CredProofs.Schemes CredProofs.Primitives
noncomputable section
namespace Sanity.Exposure
set_option maxHeartbeats 1300000

def atom : Visible.Atom Unit Unit Unit Unit := ⟨fun _ => (),((),()),()⟩
def src : Source Unit (Option (Visible.Atom Unit Unit Unit Unit)) :=
  ⟨pure (),pure (),fun _ => some (some atom),pure (some atom),0,0⟩
def plan : Schemes.Transfer Sanity.held Unit Unit Unit Unit where
  model _ _ := pure (some atom)
  digest _ _ _ := ()
  extend _ q _ _ := pure (q,[])
  verify _ _ _ t := pure (true,t)
  canAsk _ _ _ _ := True
  prior _ _ _ := {()}

theorem dominated {A : Type} (x : A) :
    (Source.mk (pure x) (pure x) (fun y => some y) (pure x) 0 0).supports (pure x) := by
  classical
  simp [Source.supports,CredProofs.succeeds]
theorem supportModel (g q : Bool) : src.supports (plan.model g q) := by
  classical
  simp [Source.supports,CredProofs.succeeds,src,plan]

theorem inScope : plan.scope := by
  intro g q d a z hz
  cases OracleComp.eq_of_mem_support_pure (q,[]) (y := z) hz
  simp

theorem couple (g q : Bool) (t : Table Unit Unit) :
    plan.consistentDraw 3 g () q t src.retained := by
  let z : Report Bool (Table Unit Unit) := ⟨some q,t,some true,t⟩
  refine ⟨pure (z,z,[]),law _,law _,?_,?_⟩
  · intro y hy
    cases (OracleComp.eq_of_mem_support_pure (z,z,[]) (y := y) hy)
    exact fun h => False.elim (h rfl)
  · intro a _
    classical
    simp

-- POS Privacy.call
example : instance% (fun h : Privacy.call => h Sanity.held plan 3 true () true table src) := by
  refine ⟨by decide,inScope,fun a _ _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _),
    supportModel true true,?_,couple true true table,(le_of_eq (dd _)).trans zero_le⟩
  simp [src]

-- POS Privacy.held
example : instance% (fun h : Privacy.held =>
    h Sanity.held plan 3 (pure (true,())) (fun _ _ _ => src)) := by
  refine ⟨by decide,⟨inScope,?_,?_⟩,(le_of_eq (dd _)).trans zero_le⟩
  · intro _ _ _ _ _ _ a _ _
    exact Finset.mem_singleton.mpr (Subsingleton.elim _ _)
  · intro g _ _ q t _
    exact ⟨supportModel g q,by simp [src],couple g q t⟩

-- POS Privacy.direct
example : instance% (fun h : Privacy.direct => h (pure true) (fun _ => pure false)
    (fun _ _ => False) (fun k a => pure (k,a)) (fun k a => pure (k,a))
    (fun _ x => pure x) 0 3) := by
  simp [contactOnly]

-- POS Privacy.twoReal
example : instance% (fun h : Privacy.twoReal => h
    (Source.mk (pure true) (pure true) some (pure true) 0 0)
    (pure true) table (fun _ : Bool => []) (pure (some true,table)) (pure (some true,table))
    (fun _ => pure (some (some true,table))) 0 3) := by
  refine ⟨by decide,dominated true,?_,law _,law _,?_,(le_of_eq (dd _)).trans zero_le⟩ <;>
    simp [Schemes.mark]

def lastStop : OnePass.Attempt (Fin 4) Unit Bool :=
  ⟨some (fun i => (i.castSucc,())),none⟩
def empty : Table (Fin 4) Unit := fun _ => none
def merged := OnePass.simulate (pure lastStop) empty
-- POS Privacy.onePass
example : premises% (fun h : Privacy.onePass =>
    h (pure ()) (fun _ : Unit ⊕ Fin 3 => (none : Option Unit)) [] (fun _ => (0,()))
      (fun _ => true) (fun _ => pure ((),fun i => (i,())))
      (fun _ _ => pure (none : Option ((Unit × Unit) × Bool)))
      (fun z => OnePass.simulate (pure z) (fun _ => none))) := by
  refine ⟨?_,by decide,Set.toFinite _,?_,?_,fun _ _ => law _,trivial⟩
  · intro x; cases x; simp
  · simp
  · simp

example : (OnePass.restore empty lastStop).1 = none ∧
    (OnePass.restore empty lastStop).2 0 = some () ∧
    (OnePass.restore empty lastStop).2 1 = some () ∧
    (OnePass.restore empty lastStop).2 2 = some () ∧
    (OnePass.restore empty lastStop).2 3 = none := by decide

-- POS Privacy.fuller
example : instance% (fun h : Privacy.fuller => h table () (fun _ x y _ _ => (x,y))
    (fun _ => true) (pure (true,some true,table)) (pure (true,some true,table))
    (fun _ => pure (some false,table)) (fun _ => pure (some false,table))) :=
  ⟨law _,fun _ _ _ => law _,law _⟩
end Sanity.Exposure
