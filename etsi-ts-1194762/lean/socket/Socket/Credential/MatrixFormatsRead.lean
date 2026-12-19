-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixFormats

/-! # An opening reader for the earlier format on every chosen presentation -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Examples

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Relay

def decode (o : Exchange.Relay.Packet old) : PrefixView.Certificate old :=
  let v : Bits := o.2.2 0
  (v,v 0,fun _ => (),fun _ => ())

theorem decoded (h : Params old) (o : Exchange.Relay.Packet old)
    (pass : old.task.check () h o.1 o.2) : valid old h o (decode o) := by
  refine ⟨⟨rfl,pass.1.1,?_⟩,pass.1.2⟩
  intro j
  have E := (pass.2 j).1
  have H := congrFun pass.1.2 (o.1.1.pick j 0)
  have link := H.symm.trans E
  change [o.2.2 0 (o.1.1.committed (o.1.1.pick j 0))] = [o.1.1.input j]
  exact congrArg (fun b => [b]) link

def priorRead {T : Type} (p : Writer old T) : Exchange.Relay.Reader old T :=
  fun h t => pure (some (decode (p.choose () h t)))

theorem priorWorks {T : Type} (p : Writer old T) :
    Exchange.Relay.fee old p (priorRead p) ≤ 0 := by
  unfold Exchange.Relay.fee
  refine le_trans (b := Pr{let _ ← Exchange.Relay.audit old p (priorRead p)}[False]) ?_
    (prEvent_false _).le
  simp only [Exchange.Relay.audit,priorRead,pure_bind]
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun h => mul_le_mul' le_rfl ?_
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun t => mul_le_mul' le_rfl ?_
  have no : ¬ Exchange.Relay.missed old p
      (h,t,some (decode (p.choose () h t))) :=
    fun hz => hz.2 ⟨_,rfl,decoded h (p.choose () h t) hz.1⟩
  simp [no]

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Examples
