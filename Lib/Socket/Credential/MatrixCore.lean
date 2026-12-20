-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixCertificate
import Socket.Credential.MatrixComparison

/-! # All four properties after changing the credential provider -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Shared
variable (d : Description) (k : Core d)
local notation "D" => (install d k)
local notation "headLaw" => coreSystem d.c k.verify k.prove

/-- Only honest comparisons use the former credential. The two adversarial projections
both use the same predicate security theorem and the installed credential's own game. -/
theorem reuseFamily (g : PublicSampler.Law d) (h : PublicSampler.Law D)
    (F δc ε δp μ ν : ℝ≥0∞)
    (earlier : d.protocol.Failure F) (safe : (headLaw).proof.Failure δc)
    (privateOld : (PublicSampler.protocol d g).Private ε)
    (privateCore : (headLaw).proof.Private δp)
    (cover : ∀ x key y, (D).task.relation () (x,key) y →
      ∃ old t pay δ, d.task.relation () (x,old) t ∧
        Agrees d x t.1 t.2.2 y.1 y.2.2 pay ∧ Simulates d pay δ ∧
        Pays d pay δ + commitmentTV d x t.1 y.1 + Pays d pay δ ≤ μ ∧
        distance (g.output x old) (h.output x key) ≤ ν)
    (a : PrefixView.CoreRules D) (b : Family.Admissible d) (permit : Family.Permitted d)
    (α η β : ℝ≥0∞) (target : PublicRules D) (i : Issue.Issuer D)
    (w : Issue.Wallet D i) (v : PrefixView.Exposure D i w) (read : Join.Policy D)
    (presentation : ∀ T (p : Relay.Writer D T), target.prover T p →
      Family.Closed D p a b permit (Family.acceptPublic D target))
    (issuance : Family.Closed D (PrefixView.client D i w v) a b permit read)
    (core : (Relay.cd D).Knowledge (pure ()) a α)
    (family : (Family.openedGame d).Knowledge (pure ()) b η)
    (binding : Composite.Secure d.c permit β)
    (s : ℕ) (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    let err := α + (η + β)
    (D).protocol.Failure (F + δc + μ) ∧
    (PublicSampler.protocol D h).Private (δp + (μ + ε + ν)) ∧
    (D).task.Knowledge (pure ()) target err ∧
    ∃ r : Relay.Reader D v.Seed, read _ (PrefixView.client D i w v) r ∧
      Join.Logged D i w err s (PrefixView.reader D i w v r) := by
  obtain ⟨complete,privacy⟩ :=
    partialReuse d k g h F δc ε δp μ ν earlier safe privateOld privateCore cover
  exact ⟨complete,privacy,
    Family.replaceKnowledge d b permit α η β k a target presentation core family binding,
    Family.substituteIssued d b permit α η β k i w v a read issuance core family binding s cap⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange
