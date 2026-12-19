-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixChange

/-! # Four guarantees after adding a predicate on existing slots -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Relay
variable (d : Description) (e : Extra d)
local notation "D" => (install d e)

/-- Reuse a single retained system in all four properties. -/
theorem addOne (F γ ε σ : ℝ≥0∞)
    (old : d.protocol.Failure F) (privateOld : d.protocol.Private ε)
    (localOk : FailureOn d e γ) (localSim : PrivateOn d e σ) (hf : F ≤ 1) (hg : γ ≤ 1)
    (adm : Accepts d) (keep : Exchange.Join.Policy d)
    (a : ExtraRules d e) (permit : BindingClass d)
    (target : Exchange.PublicRules D) (i : Issue.Issuer D)
    (w : Issue.Wallet D i) (v : PrefixView.Exposure D i w) (read : Exchange.Join.Policy D)
    (presentation : ∀ T (p : Writer D T), target.prover T p →
      Eligible d e p adm keep a permit (Exchange.Family.acceptPublic D target))
    (issuance : Eligible d e (PrefixView.client D i w v) adm keep a permit read)
    (α δ β : ℝ≥0∞)
    (prev : Earlier d adm keep α)
    (next : (nativeGame d e).Knowledge (pure ()) a δ)
    (safe : Composite.Secure d.c permit β)
    (s : ℕ) (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    let err := α + (δ + β)
    (D).protocol.Failure (F + (1-F) * γ) ∧
    (D).protocol.Private (ε + σ) ∧
    (D).task.Knowledge (pure ()) target err ∧
    ∃ r : Exchange.Relay.Reader D v.Seed, read _ (PrefixView.client D i w v) r ∧
      Exchange.Join.Logged D i w err s (PrefixView.reader D i w v r) := by
  refine ⟨conditional d e F γ old localOk hf hg,?_,
    changeKnowledge d adm keep permit e a target α δ β presentation prev next safe,
    addIssued d e adm keep a permit read α δ β i w v issuance prev next safe s cap⟩
  rintro ⟨⟩ ⟨x,pk⟩ y h
  exact onSupport d e x pk y ε σ h (privateOld () _ _ (prior_valid d e x pk y h)) localSim

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
