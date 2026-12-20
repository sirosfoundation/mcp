-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixExtraProjection

/-! # Add or replace a predicate using a retained opening certificate -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Relay
variable (d : Description) (e : Extra d)
local notation "D" => (install d e)
abbrev Accepts := ∀ T, Writer d T → Prop
abbrev ExtraRules := Individual.Admissible Unit e.S
    (d.U × PredicateStatement d.G d.Context e.Public d.L d.N e.width) e.Y (Reading d e)
abbrev BindingClass := Composite.BindingProgram d.U d.F d.R → Prop

def Earlier (adm : Accepts d) (keep : Exchange.Join.Policy d) (ε : ℝ≥0∞) : Prop :=
  ∀ T (p : Writer d T), adm T p → Exchange.Join.Certified d keep ε p

variable {T : Type} (p : Writer (install d e) T)
    (adm : Accepts d) (keep : Exchange.Join.Policy d)
    (a : ExtraRules d e) (permit : BindingClass d)
    (out : Exchange.Join.Policy (install d e))

structure Eligible : Prop where
  kept : adm _ (previous d e p)
  added : a.prover _ (nextClient d e p)
  binding : ∀ l r, keep _ (previous d e p) l → a.reader _ (nextClient d e p) r →
    permit (Exchange.Join.client D (rule d e) p (oldRead d e l) (nextRead d e r))
  reader : ∀ l r, keep _ (previous d e p) l → a.reader _ (nextClient d e p) r →
    out T p (Exchange.Join.reader D (rule d e) p (oldRead d e l) (nextRead d e r))

variable (ε δ β : ℝ≥0∞)
theorem addRecovery (closed : Eligible d e p adm keep a permit out)
    (prev : Earlier d adm keep ε)
    (next : (nativeGame d e).Knowledge (pure ()) a δ)
    (safe : Composite.Secure d.c permit β) :
    Exchange.Join.Certified D out (ε + (δ + β)) p := by
  obtain ⟨l,hl,el⟩ := prev _ _ closed.kept
  obtain ⟨r,hr,er⟩ := next _ _ closed.added
  have H := Exchange.Join.bound D (rule d e) p (oldRead d e l) (nextRead d e r)
  erw [retainedFee d e p l,nextFee d e p r] at H
  exact ⟨_,closed.reader l r hl hr,H.trans
    (add_le_add el (add_le_add er (safe _ (closed.binding l r hl hr))))⟩

theorem extendAgain (target : Accepts D)
    (closed : ∀ T (q : Writer D T), target _ q → Eligible d e q adm keep a permit out)
    (prev : Earlier d adm keep ε)
    (next : (nativeGame d e).Knowledge (pure ()) a δ)
    (safe : Composite.Secure d.c permit β) :
    Earlier D target out (ε + (δ + β)) :=
  fun _ q h => addRecovery d e q adm keep a permit out ε δ β (closed _ q h) prev next safe

theorem addIssued (i : Issue.Issuer D) (w : Issue.Wallet D i)
    (v : PrefixView.Exposure D i w)
    (closed : Eligible d e (PrefixView.client D i w v) adm keep a permit out)
    (prev : Earlier d adm keep ε)
    (next : (nativeGame d e).Knowledge (pure ()) a δ)
    (safe : Composite.Secure d.c permit β)
    (s : ℕ) (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    ∃ r : Exchange.Relay.Reader D v.Seed, out _ (PrefixView.client D i w v) r ∧
      Exchange.Join.Logged D i w (ε + (δ + β)) s (PrefixView.reader D i w v r) :=
  Exchange.Join.issue D i w v out _ s
    (addRecovery d e _ adm keep a permit out ε δ β closed prev next safe) cap

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
