-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixFormats
import Socket.Credential.MatrixOrder

/-! # Regression for the verifiable subset, rejected omissions and noninitial replacement -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Examples.Changes

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Increment
abbrev third : Extra old where
  width := 1
  Public := Bool
  Aux := Unit
  S := Unit
  Y := Option Bool
  test _ x xs _ := xs = [x]
  alg := {
    setup := pure ()
    check _ _ x y := x.selected 0 = x.input ∧ y = some x.input
    prove _ _ _ a := pure (some (a.1 0).1)
    simulated := pure ()
    simulate _ _ x := pure (some x.input) }

abbrev fourth : Extra old where
  width := 1
  Public := Bool
  Aux := Unit
  S := Unit
  Y := Option (Bool × Bool)
  test _ x xs _ := xs = [x]
  alg := {
    setup := pure ()
    check _ _ x y := x.selected 0 = x.input ∧ y = some (x.input,x.context.1)
    prove _ _ x w := pure (some ((w.1 0).1,x.context.1))
    simulated := pure ()
    simulate _ _ x := pure (some (x.input,x.context.1)) }

abbrev three := Increment.install old third
abbrev four := Increment.install old fourth
def askThree (b : Bool) : Stmt three where
  context := b
  disclosed := []
  committed := Fin.rev
  pick := Fin.cases (fun _ => (0 : Fin 2)) (fun _ _ => (0 : Fin 2))
  input := Fin.cases true (fun _ => true)
  unique := Fin.rev_injective
  distinct := List.nodup_nil
  disjoint := by simp
  subset := by
    intro i
    change Fin 3 at i
    cases i using Fin.cases with
    | zero => exact Function.injective_of_subsingleton (fun _ : Fin 1 => (0 : Fin 2))
    | succ j => exact Function.injective_of_subsingleton (fun _ : Fin 1 => (0 : Fin 2))

def two : Visible.Full old :=
  (((),Fin.cons (α := Slots Unit old.S) () (fun _ => ())),
    slots,Fin.cons (α := Slots Bits old.Y) vector (fun _ => some true))

def withThree (extra : Option Bool) : Visible.Full three :=
  Increment.insert old third two ((),extra)
def withFour (b : Bool) : Visible.Full four :=
  Increment.insert old fourth two ((),some (true,b))

theorem smaller (b : Bool) : old.task.check () two.1 (ask b,()) two.2 := by
  exact ⟨⟨fun _ h => False.elim (List.not_mem_nil h),rfl⟩,fun _ => ⟨rfl,rfl⟩⟩

theorem required (b : Bool) (x : Option Bool) :
    three.task.check () (withThree x).1 (askThree b,()) (withThree x).2 ↔ x = some true := by
  erw [pass_iff old third (askThree b) () (withThree x)]
  exact ⟨fun h => h.2.2,fun hx => ⟨smaller b,rfl,hx⟩⟩

theorem omitted (b : Bool) :
    ¬ three.task.check () (withThree none).1 (askThree b,()) (withThree none).2 := by
  rw [required]
  exact nofun

theorem replacing (b c : Bool) :
    four.task.check () (withFour b).1 (askThree c,()) (withFour b).2 ↔ b = c := by
  erw [pass_iff old fourth (askThree c) () (withFour b)]
  constructor
  · intro h
    exact congrArg Prod.snd (Option.some.inj (show some (true,b) = some (true,c) from h.2.2))
  · rintro rfl
    exact ⟨smaller b,rfl,rfl⟩

theorem unchanged (b : Bool) (x : Option Bool) :
    erase old third (withThree x) = two ∧ erase old fourth (withFour b) = two :=
  ⟨erase_insert old third two _,erase_insert old fourth two _⟩

def reorder : Equiv.Perm (Fin 3) := Equiv.swap 0 1

theorem secondPosition (b : Bool) (x : Option Bool) :
    let t := withThree x
    let j : Fin 3 := 1
    (Order.output three reorder t.2).2 j.succ = x ∧
    ((Order.reindex three reorder).task.check () (Order.context three reorder t.1)
      (Order.statement three reorder (askThree b),()) (Order.output three reorder t.2) ↔
      x = some true) := by
  exact ⟨rfl,(Order.checks three reorder _ _ _ _).trans (required b x)⟩

theorem changedCommitment (b : Bool) :
    let t := withFour b
    ¬ four.task.check () t.1 (askThree b,()) ((fun _ => false),t.2.2) := by
  intro t h
  have E := (h.2 (0 : Fin 3)).1
  exact Bool.noConfusion (show false = true from E)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Examples.Changes
