-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MatrixCertificate
import Socket.Credential.MatrixExtraRecovery

/-! A certificate for the selected predicates precedes any attachment to a
credential. A library of individual contracts is one way of obtaining it. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
open Independent OracleComp OracleSpec ENNReal MeasureTheory Issue
open Exchange.Family
set_option maxHeartbeats 2200000
attribute [local instance] Description.msgEq

variable (d : Description) (e : Extra d)
local notation "D" => (install d e)

/-- Restrict a library to the retained positions, dropping the new head. -/
def retainedRules (a : RulesFor D) : RulesFor d := fun j => a j.succ

theorem library_iff (a : RulesFor D) (ε : Fin (d.P+1) → ℝ≥0∞) :
    PredicateKnowledge D a ε ↔
      (nativeGame d e).Knowledge (pure ()) (a (0 : Fin (d.P+1))) (ε 0) ∧
      PredicateKnowledge d (retainedRules d e a) (fun j => ε j.succ) := by
  constructor
  · intro h
    exact ⟨h (0 : Fin (d.P+1)), fun j => h j.succ⟩
  · rintro ⟨fresh,old⟩ j
    cases j using Fin.cases with
    | zero => exact fresh
    | succ i => exact old i

/-- Extending the predicate library alone requires no binding game. -/
theorem qualifyMore (a : RulesFor D) (ε : Fin (d.P+1) → ℝ≥0∞)
    (old : PredicateKnowledge d (retainedRules d e a) (fun j => ε j.succ))
    (fresh : (nativeGame d e).Knowledge (pure ()) (a (0 : Fin (d.P+1))) (ε 0)) :
    (openedGame D).Knowledge (pure ()) (Exchange.Family.assembled D a)
      (ε 0 + ∑ j : Fin d.P, ε j.succ) := by
  have h := Exchange.Family.certify D a ε ((library_iff d e a ε).mpr ⟨fresh,old⟩)
  rw [← Fin.sum_univ_succ ε]
  exact h

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
