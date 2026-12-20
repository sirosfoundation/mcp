-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixExtraRecovery
import Socket.Credential.MatrixTarget

/-! # Choose a retained proof family and reuse its certificate in the target -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Relay
variable (d : Description)
    (adm : Accepts d) (keep : Exchange.Join.Policy d)
    (permit : BindingClass d)

theorem retainedFamily (x : PrefixView.CoreRules d) (b : Exchange.Family.Admissible d)
    (α ε β : ℝ≥0∞)
    (closed : ∀ T (p : Writer d T), adm _ p → Exchange.Family.Closed d p x b permit keep)
    (core : (cd d).Knowledge (pure ()) x α)
    (family : (Exchange.Family.openedGame d).Knowledge (pure ()) b ε)
    (safe : Composite.Secure d.c permit β) :
    Earlier d adm keep (α + (ε + β)) :=
  fun _ p ok => Exchange.Family.recover d p x b permit keep α ε β
    (closed _ p ok) core family safe

theorem selected (target : Exchange.PublicRules d) (ε : ℝ≥0∞)
    (earlier : Earlier d target.prover (Exchange.Family.acceptPublic d target) ε) :
    d.task.Knowledge (pure ()) target ε := by
  intro T q ok
  obtain ⟨e,good,bound⟩ := earlier T q ok
  exact ⟨_,good,(forget_error d q e).trans bound⟩

theorem selectedIssued (ε : ℝ≥0∞)
    (earlier : Earlier d adm keep ε) (i : Issue.Issuer d)
    (w : Issue.Wallet d i) (v : PrefixView.Exposure d i w)
    (ok : adm _ (PrefixView.client d i w v))
    (s : ℕ) (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    ∃ r : Exchange.Relay.Reader d v.Seed, keep _ (PrefixView.client d i w v) r ∧
      Exchange.Join.Logged d i w ε s (PrefixView.reader d i w v r) :=
  Exchange.Join.issue d i w v keep ε s (earlier _ _ ok) cap

variable (f : Extra d)
local notation "Nw" => (install d f)

/-- Change the requirement by adding f to the retained family.
No security hypothesis on any previously removed predicate. -/
theorem changeKnowledge (a : ExtraRules d f) (target : Exchange.PublicRules Nw)
    (ε δ β : ℝ≥0∞)
    (closed : ∀ T (p : Writer Nw T), target.prover _ p →
      Eligible d f p adm keep a permit (Exchange.Family.acceptPublic Nw target))
    (prev : Earlier d adm keep ε) (next : (nativeGame d f).Knowledge (pure ()) a δ)
    (safe : Composite.Secure d.c permit β) :
    (Nw).task.Knowledge (pure ()) target (ε + (δ + β)) :=
  selected Nw target _ (extendAgain d f adm keep a permit _ ε δ β _ closed prev next safe)

/-- The retained vector, authentication and openings are literally those of the new certificate. -/
theorem recordUnchanged (w : PrefixView.Certificate d) (r : Reading d f) :
    (extendAnswer d f w r).1 = w.1 ∧ (extendAnswer d f w r).2.1 = w.2.1 ∧
      (extendAnswer d f w r).2.2.2 = w.2.2.2 ∧
      (∀ j : Fin d.P, (extendAnswer d f w r).2.2.1 j.succ = w.2.2.1 j) :=
  ⟨rfl,rfl,rfl,fun _ => rfl⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
