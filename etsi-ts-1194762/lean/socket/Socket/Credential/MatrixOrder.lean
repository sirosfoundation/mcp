-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixEdit

/-! # Move one predicate in an ordered list without moving its signed coordinates -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Order

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

variable (d : Description) (ρ : Equiv.Perm (Fin d.P))

def reindex : Description where
  F := d.F
  R := d.R
  U := d.U
  G := d.G
  Context := d.Context
  L := d.L
  P := d.P
  N := d.N
  width i := d.width (ρ i)
  Public i := d.Public (ρ i)
  Aux i := d.Aux (ρ i)
  PK := d.PK
  A := d.A
  S₀ := d.S₀
  Y₀ := d.Y₀
  S i := d.S (ρ i)
  Y i := d.Y (ρ i)
  c := d.c
  dummy := d.dummy
  verify := d.verify
  phi i := d.phi (ρ i)
  core := d.core
  plugins i := d.plugins (ρ i)

local notation "D" => (reindex d ρ)
def statement (x : Stmt d) : Stmt D where
  context := x.context
  disclosed := x.disclosed
  committed := x.committed
  pick i := x.pick (ρ i)
  input i := x.input (ρ i)
  unique := x.unique
  distinct := x.distinct
  disjoint := x.disjoint
  subset i := x.subset (ρ i)

def context (h : Params d) : Params D :=
  (h.1,Fin.cons (α := Slots (D).S₀ (D).S) (h.2 0) (fun j => h.2 (ρ j).succ))
def output (y : Output d) : Output D :=
  (y.1,Fin.cons (α := Slots (D).Y₀ (D).Y) (y.2 0) (fun j => y.2 (ρ j).succ))
def transport (w : PrefixView.Certificate d) : PrefixView.Certificate D :=
  (w.1,w.2.1,fun j => w.2.2.1 (ρ j),w.2.2.2)

theorem input (h : Params d) (x : Stmt d) (y : Output d) (j : Fin d.P) :
    predicateInput (statement d ρ x) j (output d ρ y).1 = predicateInput x (ρ j) y.1 ∧
      (context d ρ h).2 j.succ = h.2 (ρ j).succ ∧
      (output d ρ y).2 j.succ = y.2 (ρ j).succ := ⟨rfl,rfl,rfl⟩

theorem checks (h : Params d) (x : Stmt d) (pk : d.PK) (y : Output d) :
    (D).task.check () (context d ρ h) (statement d ρ x,pk) (output d ρ y) ↔
      d.task.check () h (x,pk) y := by
  constructor
  · intro H
    refine ⟨H.1,?_⟩
    intro i
    obtain ⟨j,rfl⟩ := ρ.surjective i
    exact H.2 j
  · intro H
    exact ⟨H.1,fun j => H.2 (ρ j)⟩

theorem certificate (h : Params d) (x : Stmt d) (pk : d.PK) (y : Output d)
    (w : PrefixView.Certificate d) :
    Exchange.Relay.valid D (context d ρ h) ((statement d ρ x,pk),output d ρ y)
      (transport d ρ w) ↔ Exchange.Relay.valid d h ((x,pk),y) w := by
  constructor
  · intro H
    refine ⟨⟨H.1.1,H.1.2.1,?_⟩,H.2⟩
    intro i
    obtain ⟨j,rfl⟩ := ρ.surjective i
    exact H.1.2.2 j
  · intro H
    exact ⟨⟨H.1.1,H.1.2.1,fun j => H.1.2.2 (ρ j)⟩,H.2⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Order
