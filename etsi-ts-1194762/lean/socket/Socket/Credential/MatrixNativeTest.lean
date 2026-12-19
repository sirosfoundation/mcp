-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixFormatsSwap
import Socket.Credential.MatrixCertificate

/-! # One actual predicate-family argument for both transparent formats -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Examples

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Relay
variable {S X Y W : Type}
def arbitraryPrograms : Individual.Admissible Unit S X Y W :=
  ⟨fun _ _ => True, fun _ _ _ => True⟩

theorem byRead (g : Individual.Task Unit S X Y W) (f : X → Y → W)
    (sound : ∀ s x y, g.check () s x y → g.relation () x (f x y)) :
    g.Knowledge (pure ()) arbitraryPrograms 0 := by
  intro T q _
  let reader : Individual.Extractor Unit S T W := fun _ h t =>
    let o := q.choose () h t
    pure (some (f o.1 o.2))
  refine ⟨reader,trivial,?_⟩
  rw [Individual.Task.error]
  refine le_trans (b := Pr{let _ ← g.trial (pure ()) q reader}[False]) ?_ (prEvent_false _).le
  simp only [Individual.Task.trial,pure_bind,reader]
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun h => mul_le_mul' le_rfl ?_
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun t => mul_le_mul' le_rfl ?_
  have no : ¬ g.bad q ((),h,t,some (f (q.choose () h t).1 (q.choose () h t).2)) :=
    fun m => m.2 ⟨_,rfl,sound h _ _ m.1⟩
  simp [no]

def rules : RulesFor old := fun _ => arbitraryPrograms
theorem predicates : PredicateKnowledge old rules (fun _ => 0) := by
  intro j
  refine byRead _ (fun x _ => (fun i => (x.2.selected i,()),())) ?_
  intro _ x _ ok
  exact ⟨fun _ => rfl,congrArg (fun b => [b]) ok.1⟩

theorem priorCore : (cd old).Knowledge (pure ()) arbitraryPrograms 0 := by
  refine byRead _ (fun _ y => (y,y (0 : Fin 2),fun _ => ())) ?_
  intro _ _ _ h
  exact ⟨rfl,h.1,fun j => congrFun h.2 j⟩

theorem otherCore : (cd fresh).Knowledge (pure ()) arbitraryPrograms 0 := by
  refine byRead _ (fun x y =>
    let v := (show Option Bits from y).getD (fun _ => false)
    (v,(x.2.issuer,v 0),fun _ => ())) ?_
  intro _ _ y h
  obtain ⟨m,rfl,disc,link,_⟩ := h
  exact ⟨rfl,disc,fun j => congrFun link j⟩

theorem family : (Exchange.Family.openedGame old).Knowledge (pure ())
    (Exchange.Family.assembled old rules) 0 := by
  have H := Exchange.Family.certify old rules (fun _ => 0) predicates
  simpa only [Finset.sum_const_zero] using H

theorem bothFormats :
    old.task.Knowledge (pure ()) arbitraryPrograms 0 ∧ fresh.task.Knowledge (pure ()) arbitraryPrograms 0 := by
  let permit : Exchange.Family.Permitted old := fun _ => True
  have secure : Composite.Secure old.c permit 0 := fun p _ => unique p
  have K := Exchange.Family.selected old arbitraryPrograms (Exchange.Family.assembled old rules) permit 0 0 0 arbitraryPrograms
    (fun _ _ _ => ⟨trivial,fun _ => trivial,fun _ _ _ _ => trivial,fun _ _ _ _ => trivial⟩)
    priorCore family secure
  have L := Exchange.Family.replaceKnowledge old (Exchange.Family.assembled old rules) permit 0 0 0 alternate arbitraryPrograms arbitraryPrograms
    (fun _ _ _ => ⟨trivial,fun _ => trivial,fun _ _ _ _ => trivial,fun _ _ _ _ => trivial⟩)
    otherCore family secure
  rw [add_zero,add_zero] at K L
  exact ⟨K,L⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Examples
