-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixBridgeLaw
import Socket.Credential.MatrixEdit

/-! # An old whole reader with opening information in place of a key restriction -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Bridge

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Relay
variable (d : Description) (k : Core d) (f : Convert d k)
local notation "D" => (install d k)
variable {T : Type} (p : Writer (install d k) T)
    (a : PrefixView.CoreRules (install d k))
    (adm : Increment.Accepts d) (keep : Join.Policy d)
    (permit : Family.Permitted d) (out : Join.Policy (install d k))

structure Closed : Prop where
  core : a.prover _ (localProver D p)
  seeded : ∀ l, a.reader _ (localProver D p) l →
    ∃ r : Seeded D T, Realizes D r l ∧ adm _ (Relay.prior d k f p r) ∧
      ∀ e, keep _ (Relay.prior d k f p r) e →
        permit (binding d k p r e) ∧ out _ p (read d k p r e)

variable (α ε β : ℝ≥0∞)
theorem recover (translate : Accepts d k f)
    (ok : Closed d k f p a adm keep permit out)
    (core : (cd D).Knowledge (pure ()) a α)
    (old : Increment.Earlier d adm keep ε)
    (safe : Composite.Secure d.c permit β) :
    Join.Certified D out (α + (ε + β)) p := by
  obtain ⟨l,hl,el⟩ := core _ _ ok.core
  obtain ⟨r,law,pr,cl⟩ := ok.seeded l hl
  obtain ⟨e,he,ee⟩ := old _ _ pr
  obtain ⟨valid,allowed⟩ := cl e he
  exact ⟨_,allowed,(cost d k f p r e translate l law).trans
    (add_le_add el (add_le_add ee (safe _ valid)))⟩

theorem knowledge (target : PublicRules D) (translate : Accepts d k f)
    (ok : ∀ T (q : Writer D T), target.prover T q →
      Closed d k f q a adm keep permit (Family.acceptPublic D target))
    (core : (cd D).Knowledge (pure ()) a α)
    (old : Increment.Earlier d adm keep ε)
    (safe : Composite.Secure d.c permit β) :
    (D).task.Knowledge (pure ()) target (α + (ε + β)) :=
  Increment.selected D target _ (fun _ q h =>
    recover d k f q a adm keep permit _ α ε β translate (ok _ q h) core old safe)

theorem issued (i : Issue.Issuer D) (w : Issue.Wallet D i)
    (v : PrefixView.Exposure D i w) (translate : Accepts d k f)
    (ok : Closed d k f (PrefixView.client D i w v) a adm keep permit out)
    (core : (cd D).Knowledge (pure ()) a α)
    (old : Increment.Earlier d adm keep ε)
    (safe : Composite.Secure d.c permit β)
    (s : ℕ) (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    ∃ e : Relay.Reader D v.Seed, out _ (PrefixView.client D i w v) e ∧
      Join.Logged D i w (α + (ε + β)) s (PrefixView.reader D i w v e) :=
  Join.issue D i w v out _ s
    (recover d k f _ a adm keep permit out α ε β translate ok core old safe) cap

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Bridge
