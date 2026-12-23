import Audit.Sanity.UnitSample
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

open Installation

def mr (i : Fin F.count) := all (F.memberGame mem i)
def price : Fin F.count → Cost := fun _ => 0
theorem mk : ∀ i, (F.memberGame mem i).Knowledge (mr i) 0 :=
  fun i => witnessFor (fv i) fun _ _ => ⟨trivial,fun _ => rfl⟩
theorem cl : (F.blocks mem).closes (all _) mr :=
  fun _ _ _ _ => ⟨fun _ => trivial,fun _ _ => trivial⟩
theorem wiredTwo : instance% (fun h : Lem.wiring => h F mem) := by
  refine ⟨?_,?_⟩
  · intro i
    refine ⟨?_,?_⟩
    · change Fin 2 at i
      fin_cases i <;> exact law _
    · intro _ _; rfl
  · intro h _ z a
    refine ⟨?_,?_⟩
    · intro i
      exact ⟨trivial,a.2.2 i⟩
    · intro outs hos
      choose v hv _ using hos
      have eq : outs = fun i => some (v i) := funext hv
      rw [eq]
      exact ⟨_,rfl,fun _ => ⟨trivial,fun _ => rfl⟩⟩
-- POS Lem.wiring
example : instance% (fun h : Lem.wiring => h F mem) := wiredTwo
theorem groupOK : (F.blocks mem).qualifies (all _) ![0,0] := by
  refine ⟨wiredTwo,mr,cl,?_⟩
  intro i
  change Fin 2 at i
  fin_cases i <;> exact mk _

-- POS Lem.selection
example : premises% (fun h : Lem.selection => h (F.game mem) (F.blocks mem) (all _) ![0,0]) :=
  ⟨groupOK,trivial⟩
-- POS Lem.members
example : premises% (fun h : Lem.members => h F mem (all _) mr price) := ⟨cl,mk,trivial⟩
-- POS Lem.memberKnowledge
example : premises% (fun h : Lem.memberKnowledge => h s id (classes True) (all _) mr 0 0 price) :=
  ⟨coreKnown,noCollision,cl,mk,fun _ _ _ _ => ⟨⟨trivial,trivial⟩,fun _ _ => ⟨trivial,trivial⟩⟩,trivial⟩
-- POS Lem.memberIssue
example : premises% (fun h : Lem.memberIssue => h (start True) Unit 1 (wallet True)
    (classes True) (fun _ => True) (fun _ => True) mr 0 0 price) :=
  ⟨publicVectors,coreKnown,noCollision,cl,mk,⟨⟨trivial,trivial⟩,fun _ _ => ⟨⟨trivial,trivial⟩,trivial⟩⟩,trivial⟩
-- POS EditRule.extendKnowledge
example : premises% (fun h : EditRule.extendKnowledge => h s id 2 3 scale (programs (all _))
    (F.blocks mem) 0 0 0 0) :=
  ⟨by decide,groupOK,coreKnown,noCollision,fun _ _ _ _ => ⟨⟨trivial,trivial⟩,fun _ _ => ⟨trivial,trivial⟩⟩,trivial⟩
-- POS EditRule.extendIssuance
example : premises% (fun h : EditRule.extendIssuance => h (start True) Unit 1 (wallet True)
    2 3 scale (access fun _ => True) (access fun _ => True) (F.blocks mem) 0 0 0 0) :=
  ⟨publicVectors,by decide,groupOK,coreKnown,noCollision,⟨⟨trivial,trivial⟩,fun _ _ => ⟨⟨trivial,trivial⟩,trivial⟩⟩,trivial⟩
-- POS EditRule.changeKnowledge
example : premises% (fun h : EditRule.changeKnowledge => h F mem (all _) 0 familyKnown
    good id (classes True) (all _) 0 0) :=
  ⟨rfl,coreKnown,noCollision,fun _ _ _ _ => ⟨⟨trivial,trivial⟩,fun _ _ => ⟨trivial,trivial⟩⟩,trivial⟩
-- POS EditRule.changeIssuance
example : premises% (fun h : EditRule.changeIssuance => h F mem (all _) 0 familyKnown
    good (start True) Unit 1 (wallet True) (classes True) (fun _ => True) (fun _ => True) 0 0) :=
  ⟨publicVectors,rfl,coreKnown,noCollision,⟨⟨trivial,trivial⟩,fun _ _ => ⟨⟨trivial,trivial⟩,trivial⟩⟩,trivial⟩
end Sanity
