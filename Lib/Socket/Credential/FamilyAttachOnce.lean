-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilyExtend

/-! Attach a larger family once, for both the chosen-statement and
the signing experiments. The installation still owes closure for its
actual readers, binding client and both projections. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment.Batch
open Independent OracleComp OracleSpec ENNReal MeasureTheory Issue
open Exchange.Relay Exchange.Family
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

variable (d : Description) (e : Extra d)
local notation "D" => (install d e)
local notation "Z" => (0 : Fin (d.P+1))

variable (a : Exchange.Family.Admissible d) (b : ExtraRules d e)
    (k : Exchange.Core (install d e))

local notation "Y" => (Exchange.install D k)
local notation "Q" => (rules d e a b)

theorem attachOnce (x : PrefixView.CoreRules Y) (permit : Permitted D)
    (target : Exchange.PublicRules Y) (i : Issue.Issuer Y) (w : Issue.Wallet Y i)
    (v : PrefixView.Exposure Y i w) (read : Exchange.Join.Policy Y)
    (presentation : ∀ T (p : Writer Y T), target.prover T p →
      Closed Y p x Q permit (acceptPublic Y target))
    (issuance : Closed Y (PrefixView.client Y i w v) x Q permit read)
    (α η δ β : ℝ≥0∞)
    (core : (cd Y).Knowledge (pure ()) x α)
    (previous : (openedGame d).Knowledge (pure ()) a η)
    (next : (nativeGame d e).Knowledge (pure ()) b δ)
    (binding : Composite.Secure d.c permit β)
    (s : ℕ) (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    let err := α + ((η + δ) + β)
    (Y).task.Knowledge (pure ()) target err ∧
    ∃ r : Exchange.Relay.Reader Y v.Seed, read _ (PrefixView.client Y i w v) r ∧
      Exchange.Join.Logged Y i w err s (PrefixView.reader Y i w v r) := by
  have qualified := extend d e a b η δ previous next
  exact ⟨replaceKnowledge D Q permit α _ β k x target presentation core qualified binding,
    substituteIssued D Q permit α _ β k i w v x read issuance core qualified binding s cap⟩

/-- At the same prices, reattaching once saves the old comparison in the
bound. This makes no assertion about equality of different binding clients. -/
theorem oneComparison (α η δ β γ : ℝ≥0∞) :
    α + ((η + δ) + β) ≤ (α + (η + γ)) + (δ + β) := by
  simp only [add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl le_add_self)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment.Batch
