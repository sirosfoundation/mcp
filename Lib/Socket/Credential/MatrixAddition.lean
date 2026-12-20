-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IncrementProtocol
import Socket.Credential.TypedConditionalFailure

/-! # Projection of an arbitrary submitted packet and its rejection event -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Shared
variable (d : Description) (e : Extra d)
local notation "D" => (install d e)
variable (z : Issue.Stmt (install d e)) (pk : d.PK)

def extraPass (t : Visible.Full D) : Prop :=
  e.alg.check t.1.1 (t.1.2 (0 : Fin (d.P+1)).succ)
    (predicateInput z (0 : Fin (d.P+1)) t.2.1) (t.2.2 (0 : Fin (d.P+1)).succ)

def keptPass (t : Visible.Full D) : Prop :=
  d.task.check () (erase d e t).1 (prior d e z,pk) (erase d e t).2

theorem pass_iff (t : Visible.Full D) :
    (D).task.check () t.1 (z,pk) t.2 ↔ keptPass d e z pk t ∧ extraPass d e z t := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun i => h.2 i.succ⟩,h.2 (0 : Fin (d.P+1))⟩
  · rintro ⟨h,new⟩
    refine ⟨h.1,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact new
    | succ i => exact h.2 i

variable (w : Visible.Witness (install d e))
theorem rejection_split :
    Reliability.whole D z pk w =
      Reliability.whole d (prior d e z) pk (before d e w) +
      Pr{let t ← (D).protocol.honest () (z,pk) w}[
        ¬ extraPass d e z t ∧ keptPass d e z pk t] := by
  unfold Reliability.whole
  rw [← (projection d e z pk w).prEvent_eq,prEvent_map,
      prEvent_eq_prEvent_and_add_prEvent_and_not _ _ (fun t => ¬ keptPass d e z pk t)]
  refine congrArg₂ (· + ·) (prEvent_congr _ _ _ ?_) (prEvent_congr _ _ _ ?_)
  · intro t
    rw [pass_iff]
    exact ⟨And.right, fun h => ⟨fun ht => h ht.1,h⟩⟩
  · intro t
    rw [pass_iff,not_not]
    exact ⟨fun h => ⟨fun y => h.1 ⟨h.2,y⟩,h.2⟩,fun h => ⟨fun y => h.1 y.2,h.2⟩⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
