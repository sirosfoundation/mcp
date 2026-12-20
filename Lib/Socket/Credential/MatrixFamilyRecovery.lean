-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixFamilyRule
import Socket.Credential.MatrixIssuer

/-! # Reusable family recovery under a new core and its own issuer -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Relay
variable (d : Description)
abbrev Permitted := Composite.BindingProgram d.U d.F d.R → Prop
variable {T : Type} (p : Writer d T)
    (a : PrefixView.CoreRules d) (b : Admissible d) (permit : Permitted d)
    (keep : Join.Policy d)

structure Closed : Prop where
  core : a.prover _ (localProver d p)
  family : b.prover _ (familyProver d p)
  binding : ∀ l r, a.reader _ (localProver d p) l → b.reader _ (familyProver d p) r →
    permit (Join.client d (rule d) p (lp d l) (rp d r))
  reader : ∀ l r, a.reader _ (localProver d p) l → b.reader _ (familyProver d p) r →
    keep T p (Join.reader d (rule d) p (lp d l) (rp d r))

variable (α ε β : ℝ≥0∞)
theorem recover (closed : Closed d p a b permit keep)
    (core : (cd d).Knowledge (pure ()) a α)
    (family : (openedGame d).Knowledge (pure ()) b ε)
    (safe : Composite.Secure d.c permit β) :
    Join.Certified d keep (α + (ε + β)) p := by
  obtain ⟨l,hl,el⟩ := core _ _ closed.core
  obtain ⟨r,hr,er⟩ := family _ _ closed.family
  have H := Join.bound d (rule d) p (lp d l) (rp d r)
  rw [coreFee,familyFee] at H
  exact ⟨_,closed.reader l r hl hr,H.trans
    (add_le_add el (add_le_add er (safe _ (closed.binding l r hl hr))))⟩

variable (k : Core d)
local notation "Nw" => (install d k)

/-- All cryptographic obligations on the credential side concern the installed core. -/
theorem substitute {U : Type} (q : Writer Nw U) (x : PrefixView.CoreRules Nw)
    (read : Join.Policy Nw) (closed : Closed Nw q x b permit read)
    (core : (cd Nw).Knowledge (pure ()) x α)
    (family : (openedGame d).Knowledge (pure ()) b ε)
    (safe : Composite.Secure d.c permit β) :
    Join.Certified Nw read (α + (ε + β)) q :=
  recover Nw q x b permit read α ε β closed core ((sameKnowledge d k b ε).mpr family) safe

theorem substituteIssued (i : Issue.Issuer Nw) (w : Issue.Wallet Nw i)
    (v : PrefixView.Exposure Nw i w) (x : PrefixView.CoreRules Nw)
    (read : Join.Policy Nw)
    (closed : Closed Nw (PrefixView.client Nw i w v) x b permit read)
    (core : (cd Nw).Knowledge (pure ()) x α)
    (family : (openedGame d).Knowledge (pure ()) b ε)
    (safe : Composite.Secure d.c permit β) (s : ℕ)
    (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    ∃ e : Relay.Reader Nw v.Seed, read _ (PrefixView.client Nw i w v) e ∧
      Join.Logged Nw i w (α + (ε + β)) s (PrefixView.reader Nw i w v e) :=
  Join.issue Nw i w v read _ s
    (substitute d b permit α ε β k _ x read closed core family safe) cap

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family
