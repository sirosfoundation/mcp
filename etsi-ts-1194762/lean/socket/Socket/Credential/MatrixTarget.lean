-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixFamilyRecovery

/-! # Security of a selected family, including deletion and core replacement -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Relay
variable (d : Description)
    (a : PrefixView.CoreRules d) (b : Admissible d) (permit : Permitted d)
    (α ε β : ℝ≥0∞)

def acceptPublic (rules : PublicRules d) : Join.Policy d :=
  fun T q e => rules.reader T q (Relay.forget d e)

/-- Only the chosen family appears in the hypotheses. A removed component need not admit
an extractor, a simulator or an extension of a maliciously chosen packet. -/
theorem selected (target : PublicRules d)
    (closed : ∀ T (p : Writer d T), target.prover T p →
      Closed d p a b permit (acceptPublic d target))
    (core : (cd d).Knowledge (pure ()) a α)
    (family : (openedGame d).Knowledge (pure ()) b ε)
    (safe : Composite.Secure d.c permit β) :
    d.task.Knowledge (pure ()) target (α + (ε + β)) := by
  intro T q ok
  obtain ⟨e,good,bound⟩ :=
    recover d q a b permit _ α ε β (closed T q ok) core family safe
  exact ⟨_,good,(Relay.forget_error d q e).trans bound⟩

theorem selectedIssued (i : Issue.Issuer d) (w : Issue.Wallet d i)
    (v : PrefixView.Exposure d i w) (read : Join.Policy d)
    (closed : Closed d (PrefixView.client d i w v) a b permit read)
    (core : (cd d).Knowledge (pure ()) a α)
    (family : (openedGame d).Knowledge (pure ()) b ε)
    (safe : Composite.Secure d.c permit β) (s : ℕ)
    (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    ∃ e : Relay.Reader d v.Seed, read _ (PrefixView.client d i w v) e ∧
      Join.Logged d i w (α + (ε + β)) s (PrefixView.reader d i w v e) :=
  Join.issue d i w v read _ s (recover d _ a b permit read α ε β closed core family safe) cap

variable (k : Core d)
local notation "Nw" => (install d k)
theorem replaceKnowledge (x : PrefixView.CoreRules Nw) (target : PublicRules Nw)
    (closed : ∀ T (p : Writer Nw T), target.prover T p →
      Closed Nw p x b permit (acceptPublic Nw target))
    (core : (cd Nw).Knowledge (pure ()) x α)
    (family : (openedGame d).Knowledge (pure ()) b ε)
    (safe : Composite.Secure d.c permit β) :
    (Nw).task.Knowledge (pure ()) target (α + (ε + β)) :=
  selected Nw x b permit α ε β target closed core ((sameKnowledge d k b ε).mpr family) safe

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family
