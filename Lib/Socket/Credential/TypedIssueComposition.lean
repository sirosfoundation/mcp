-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedIssuePlugins

/-! # From ordinary predicate knowledge to one issued credential

Only the credential reader operates on a live issuance prefix. The
binding client creates its own issuer. Each predicate hypothesis is
the usual local game on its own setup, relation and proof algorithm.
Admissibility refers to the actual tape rather than just its output
distribution. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
variable (d : Description)
attribute [local instance] Point.msgEq
variable (i : Issuer d) (p : Wallet d i) (e : CoreReader d i p) (t : Tape d i p)
local notation "m" => d.point.whole
local notation "wp" => (wallet d i p t)
local notation "SideView" => (Base d i p t)
local notation "wr" => (writer d i p t)

abbrev RulesFor := ∀ j : Fin d.P, Rules d.U (d.S j)
  (PredicateStatement d.G d.Context (d.Public j) d.L d.N (d.width j)) (d.Y j)
  (EvidenceAt d.F d.R (d.Aux j) (d.width j))

variable (rules : RulesFor d) (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

def PredicateKnowledge (ε : Fin d.P → ℝ≥0∞) : Prop :=
  ∀ j, let a := pluginSystems d.c d.phi d.plugins j
       (a.task.single a.setup).Knowledge (pure ()) (rules j) (ε j)

def Allowed (r : NativeReaders d i p t) : Prop :=
  ∀ j, (rules j).reader _ (d.point.split wr j.succ) (r j)

structure Closed : Prop where
  client : ∀ j : Fin d.P, (rules j).prover _ (d.point.split wr j.succ)
  report : ∀ r, Allowed d i p t rules r → permitted (bindingClient d i p e t r)

variable (ε : Fin d.P → ℝ≥0∞) (β : ℝ≥0∞)

theorem composition
    (close : Closed d i p e t rules permitted)
    (know : PredicateKnowledge d rules ε)
    (secure : Composite.Secure d.c permitted β) :
    recoveryLoss d i p e ≤
      cdLoss d i p e + (∑ j, ε j) + β + advantage d i p e := by
  have one (j : Fin d.P) : ∃ f : Native d i p t j,
      (rules j).reader _ (d.point.split wr j.succ) f ∧
        (d.point.component j.succ).error (pure ()) (d.point.split wr j.succ) f ≤ ε j :=
    know j _ _ (close.client j)
  choose r hr he using one
  exact (ordinary d i p e t r).trans
    (add_le_add (add_le_add (add_le_add le_rfl (Finset.sum_le_sum (fun j _ => he j)))
      (secure _ (close.report r hr))) le_rfl)

/-- The upper bound does not require the reader to be given the
issuer state. Its signature challenger receives just the original
issuance queries. The derived forgery term remains explicit. -/
theorem unforge
    (close : Closed d i p e t rules permitted)
    (know : PredicateKnowledge d rules ε)
    (secure : Composite.Secure d.c permitted β)
    (s : ℕ)
    (bound : ∀ pk h, IsQueryBoundP (p.before pk h) (fun u => u.isRight = true) s) :
    (Prod.fst <$> trial d i p e =ᵈ play d i p) ∧
    win d i p ≤ recoveryLoss d i p e ∧
    recoveryLoss d i p e ≤ cdLoss d i p e + (∑ j, ε j) + β + advantage d i p e ∧
    ∀ pk, IsQueryBoundP (forger d i p e pk) (fun u => u.isRight = true) s :=
  ⟨trial_law d i p e, win_le d i p e,
    composition d i p e t rules permitted ε β close know secure, calls d i p e s bound⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue
