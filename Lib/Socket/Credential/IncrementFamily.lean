-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IncrementSlots

/-! # One more predicate on the existing commitments

The new role is first among predicates. Every old role keeps its signed
positions, public input, algorithm and auxiliary type. Slots can overlap. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Exchange.Shared
attribute [local instance] Description.msgEq

variable (d : Description)

structure Extra where
  width : ℕ
  Public : Type
  Aux : Type
  S : Type
  Y : Type
  test : (Fin width → Fin d.L) → Public → List d.F → Aux → Prop
  alg : Algorithms d.U S (PredicateStatement d.G d.Context Public d.L d.N width)
    Y (EvidenceAt d.F d.R Aux width)

variable (e : Extra d)

def install : Description where
  F := d.F
  R := d.R
  U := d.U
  G := d.G
  Context := d.Context
  L := d.L
  P := d.P + 1
  N := d.N
  width := Fin.cases e.width d.width
  Public := Slots e.Public d.Public
  Aux := Slots e.Aux d.Aux
  PK := d.PK
  A := d.A
  S₀ := d.S₀
  Y₀ := d.Y₀
  S := Slots e.S d.S
  Y := Slots e.Y d.Y
  c := d.c
  dummy := d.dummy
  verify := d.verify
  phi := Fin.cases e.test d.phi
  core := d.core
  plugins := Fin.cases e.alg d.plugins

local notation "D" => (install d e)

def prior (z : Stmt D) : Stmt d where
  context := z.context
  disclosed := z.disclosed
  committed := z.committed
  pick j := z.pick j.succ
  input j := z.input j.succ
  unique := z.unique
  distinct := z.distinct
  disjoint := z.disjoint
  subset j := z.subset j.succ

def before (w : Visible.Witness D) : Visible.Witness d :=
  (w.1,w.2.1,fun j => w.2.2 j.succ)

theorem prior_valid (z : Stmt D) (pk : d.PK) (w : Visible.Witness D)
    (ok : (D).task.relation () (z,pk) w) :
    d.task.relation () (prior d e z,pk) (before d e w) :=
  ⟨ok.1,ok.2.1,fun j => ok.2.2 j.succ⟩

theorem retained (z : Stmt D) (pk : d.PK) (w : Visible.Witness D)
    (v : Exchange.Shared.Vector d) (r : Tape d) (j : Fin d.P) :
    coreInput z pk v = coreInput (prior d e z) pk v ∧
    predicateInput z j.succ v = predicateInput (prior d e z) j v ∧
    evidence D z w.1 w.2.2 r j.succ =
      evidence d (prior d e z) w.1 (before d e w).2.2 r j := ⟨rfl,rfl,rfl⟩

def insert (x : Visible.Full d) (b : e.S × e.Y) : Visible.Full D :=
  ((x.1.1,push (S := d.S) x.1.2 b.1),x.2.1,push (S := d.Y) x.2.2 b.2)

def erase (x : Visible.Full D) : Visible.Full d :=
  ((x.1.1,drop (S := d.S) (A := e.S) x.1.2),x.2.1,drop (S := d.Y) (A := e.Y) x.2.2)

theorem erase_insert (x : Visible.Full d) (b : e.S × e.Y) :
    erase d e (insert d e x b) = x := by
  exact Prod.ext (Prod.ext rfl (drop_push (S := d.S) x.1.2 b.1))
    (Prod.ext rfl (drop_push (S := d.Y) x.2.2 b.2))

theorem pack (u : d.U) (v : Exchange.Shared.Vector d) (cd : Restore.CorePair d)
    (b : e.S × e.Y) (ys : Restore.Predicates d) :
    Restore.joinAll D u v cd (Fin.cons (α := Exchange.Shared.Local D) b ys) =
      insert d e (Restore.joinAll d u v cd ys) b := by
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
  all_goals
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ h => rfl

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
