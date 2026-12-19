-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixBridgeRecovery

/-! # Two transparent test formats and two overlapping predicates -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Examples

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

/- This finite example is an interface regression. The authenticators are public data.
It makes no unforgeability or privacy claim. -/
def plain : Commitment Bool Unit Unit Bool where
  setup := pure ()
  coins _ := pure ()
  apply _ b _ := b
  dummy _ := pure false

abbrev Bits := Fin 2 → Bool
abbrev old : Description where
  F := Bool
  R := Unit
  U := Unit
  G := Bool
  PK := Unit
  A := Bool
  Context := Bool
  L := 2
  N := 2
  P := 2
  width _ := 1
  Public _ := Bool
  Aux _ := Unit
  S₀ := Unit
  Y₀ := Bits
  S _ := Unit
  Y _ := Option Bool
  c := plain
  dummy := false
  verify _ m a := a = m 0
  phi _ _ input xs _ := xs = [input]
  core := {
    setup := pure ()
    check _ _ x m := (∀ a ∈ x.disclosed, m a.1 = a.2) ∧ x.context.2 = m ∘ x.committed
    prove _ _ _ w := pure w.1
    simulated := pure ()
    simulate _ _ _ := pure (fun _ => false) }
  plugins _ := {
    setup := pure ()
    check _ _ x y := x.selected 0 = x.input ∧ y = some x.input
    prove _ _ _ w := pure (some (w.1 0).1)
    simulated := pure ()
    simulate _ _ x := pure (some x.input) }

abbrev alternate : Exchange.Core old where
  PK := Bool
  A := Bool × Bool
  S := Bool
  Y := Option Bits
  verify key m a := a = (key,m 0)
  prove := {
    setup := $ᵗ Bool
    check _ s x y := ∃ m, y = some m ∧ (∀ a ∈ x.disclosed, m a.1 = a.2) ∧
      x.context.2 = m ∘ x.committed ∧ (s = true ∨ s = false)
    prove _ _ _ w := pure (some w.1)
    simulated := $ᵗ Bool
    simulate _ _ _ := pure none }

abbrev fresh := Exchange.install old alternate

def ask (ctx : Bool) : Stmt old where
  context := ctx
  disclosed := []
  committed := Fin.rev
  pick _ _ := 0
  input _ := true
  unique := Fin.rev_injective
  distinct := List.nodup_nil
  disjoint := by simp
  subset _ := Function.injective_of_subsingleton _

def vector : Bits := fun i => decide (i = 1)
def slots : Bits := vector ∘ Fin.rev
def settings (s : Bool) : Params fresh :=
  ((),Fin.cons (α := Slots Bool old.S) s (fun _ => ()))
def response : Output fresh :=
  (slots,Fin.cons (α := Slots (Option Bits) old.Y) (some vector) (fun _ => some true))

theorem overlap : (ask false).committed ((ask false).pick (0 : Fin 2) 0) = (1 : Fin 2) ∧
    (ask false).committed ((ask false).pick (1 : Fin 2) 0) = (1 : Fin 2) := ⟨rfl,rfl⟩

theorem accepts (s ctx pk : Bool) :
    fresh.task.check () (settings s) (ask ctx,pk) response := by
  refine ⟨⟨vector,rfl,?_,rfl,?_⟩,fun _ => ⟨rfl,rfl⟩⟩
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · change s = true ∨ s = false
    cases s <;> simp

theorem reused (a : Exchange.Family.Admissible old) (ε : ℝ≥0∞) :
    (Exchange.Family.openedGame fresh).Knowledge (pure ()) a ε ↔
      (Exchange.Family.openedGame old).Knowledge (pure ()) a ε :=
  Exchange.Family.sameKnowledge old alternate a ε

/-- Only use the public core proof in this typed conversion. -/
def convert : Exchange.Relay.Convert old alternate :=
  fun _ _ _ _ _ _ packet _ => ((),packet.getD (fun _ => false))

theorem usable : Exchange.Bridge.Accepts old alternate convert := by
  intro u s t x pk v π w pass _
  obtain ⟨m,rfl,showing,links,_⟩ := pass
  exact ⟨showing,links⟩

theorem noAnchor : ¬ Exchange.Relay.Compatible old alternate convert := by
  intro H
  have K := (H () () false (ask false) false slots (some vector)
    (vector,(false,false),fun _ => ()) (accepts false false false).1
    ⟨rfl,fun _ h => False.elim (List.not_mem_nil h),fun _ => rfl⟩).2
    (fun _ => false) false rfl (fun _ h => False.elim (List.not_mem_nil h))
    (0 : Fin 2) 0
  exact Bool.noConfusion (show false = true from K)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Examples
