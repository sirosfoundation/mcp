-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixTarget
import Socket.Credential.MatrixFamilyUnion

/-! # One native family covers both chosen presentations and a replacement signing game -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Relay
variable (d : Description) (k : Core d)
local notation "D" => (install d k)
variable (base : RulesFor d) (a : PrefixView.CoreRules (install d k))
    (permit : Permitted d) (α β : ℝ≥0∞) (ε : Fin d.P → ℝ≥0∞)

/-- Instantiate the same credential-independent family rule in the two different projections. -/
theorem both (target : PublicRules D) (i : Issue.Issuer D)
    (w : Issue.Wallet D i) (v : PrefixView.Exposure D i w) (read : Join.Policy D)
    (presentation : ∀ T (p : Writer D T), target.prover T p →
      Closed D p a (assembled d base) permit (acceptPublic D target))
    (issuance : Closed D (PrefixView.client D i w v) a (assembled d base) permit read)
    (core : (cd D).Knowledge (pure ()) a α)
    (predicates : PredicateKnowledge d base ε)
    (safe : Composite.Secure d.c permit β)
    (s : ℕ) (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    let err := α + ((∑ j, ε j) + β)
    (D).task.Knowledge (pure ()) target err ∧
      ∃ e : Relay.Reader D v.Seed, read _ (PrefixView.client D i w v) e ∧
        Join.Logged D i w err s (PrefixView.reader D i w v e) := by
  have H := certify d base ε predicates
  exact ⟨replaceKnowledge d (assembled d base) permit α _ β k a target presentation core H safe,
    substituteIssued d (assembled d base) permit α _ β k i w v a read issuance core H safe s cap⟩

theorem ordinary (target : PublicRules D) (i : Issue.Issuer D)
    (w : Issue.Wallet D i) (early : Early D i w) (read : Join.Policy D)
    (presentation : ∀ T (p : Writer D T), target.prover T p →
      Closed D p a (assembled d base) permit (acceptPublic D target))
    (issuance : Closed D (PrefixView.client D i w (PrefixView.early D i w early))
      a (assembled d base) permit read)
    (core : (cd D).Knowledge (pure ()) a α)
    (predicates : PredicateKnowledge d base ε)
    (safe : Composite.Secure d.c permit β)
    (s : ℕ) (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    let err := α + ((∑ j, ε j) + β)
    (D).task.Knowledge (pure ()) target err ∧
      ∃ e : PrefixView.Reader D i w, Join.Logged D i w err s e := by
  obtain ⟨kp,_,_,hp⟩ := both d k base a permit α β ε target i w (PrefixView.early D i w early)
    read presentation issuance core predicates safe s cap
  exact ⟨kp,_,hp⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family
