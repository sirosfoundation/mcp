-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixSupport
import Socket.Credential.HiddenFlag

/-! # A stricter one-bit lower bound needs only one direction of coverage -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment.Interval

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Shared
abbrev base := HiddenFlag.target

/-- Small functional test on the interval {false,true}. Accepted messages are the public
lower bound and above. Proofs reveal their value here and no privacy result is assumed. -/
def range (strict : Bool) : Extra base where
  width := 1
  Public := Unit
  Aux := Unit
  S := Unit
  Y := Option Bool
  test _ _ xs _ := strict = true → xs = [true]
  alg := {
    setup := pure ()
    check _ _ _ y := ∃ a, y = some a ∧ (strict = true → a = true)
    prove _ _ _ w := pure (some (w.1 0).1)
    simulated := pure ()
    simulate _ _ _ := pure (some true) }

abbrev profile (strict : Bool) := install base (range strict)
def request (strict : Bool) : Stmt (profile strict) where
  context := ()
  disclosed := []
  committed := id
  pick := Fin.cases id (fun _ => id)
  input := Fin.cases () (fun _ => ())
  unique := Function.injective_id
  distinct := List.nodup_nil
  disjoint := by simp
  subset := by
    intro i
    cases i using Fin.cases with
    | zero => exact Function.injective_id
    | succ _ => exact Function.injective_id

def instanceAt (strict b : Bool) : Visible.Witness (profile strict) :=
  (fun _ => b,(),Fin.cases () (fun _ => ()))

theorem passes (strict b : Bool) (ok : strict = true → b = true) :
    (profile strict).task.relation () (request strict,true) (instanceAt strict b) := by
  refine ⟨trivial,fun _ h => False.elim (List.not_mem_nil h),?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    intro h
    change [b] = [true]
    rw [ok h]
  | succ _ => trivial

theorem tighter : CoversChange base (range false) (range true) := by
  intro x pk v h
  refine ⟨x,v,⟨h.1,h.2.1,?_⟩,rfl,rfl⟩
  intro i
  cases i using Fin.cases with
  | zero => exact fun g => Bool.noConfusion g
  | succ j => exact h.2.2 j.succ

theorem wider : ¬ CoversChange base (range true) (range false) := by
  intro cover
  obtain ⟨y,w,hw,_,hwit⟩ := cover _ _ _ (passes false false (fun h => Bool.noConfusion h))
  have V := congrArg (fun u : Visible.Witness base => u.1) hwit
  have K : w.1 = fun _ => false := V
  have L := hw.2.2 (0 : Fin 2) rfl
  change List.ofFn (fun j : Fin 1 => w.1 (y.committed (y.pick (0 : Fin 2) j))) = [true] at L
  rw [K] at L
  change [false] = [true] at L
  cases L

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment.Interval
