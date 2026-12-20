-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixRecord
import Socket.Credential.MatrixSupport

/-! # Four guarantees for changing one predicate on existing slots -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Relay
variable (d : Description) (e f : Extra d)
local notation "D" => (install d f)

/-- Honest comparisons use coverage only on the replacement's domain.
Adversarial guarantees use the common retained certificate on the actual projections. -/
theorem replaceOne (F γ ε σ : ℝ≥0∞)
    (old : (install d e).protocol.Failure F) (privateOld : (install d e).protocol.Private ε)
    (cover : CoversChange d e f) (localOk : FailureOn d f γ)
    (localSim : PrivateOn d f σ) (hf : F ≤ 1) (hg : γ ≤ 1)
    (adm : Accepts d) (keep : Exchange.Join.Policy d)
    (a : ExtraRules d f) (permit : BindingClass d)
    (target : Exchange.PublicRules D) (i : Issue.Issuer D)
    (w : Issue.Wallet D i) (v : PrefixView.Exposure D i w) (read : Exchange.Join.Policy D)
    (presentation : ∀ T (p : Writer D T), target.prover T p →
      Eligible d f p adm keep a permit (Exchange.Family.acceptPublic D target))
    (issuance : Eligible d f (PrefixView.client D i w v) adm keep a permit read)
    (α δ β : ℝ≥0∞)
    (prev : Earlier d adm keep α)
    (next : (nativeGame d f).Knowledge (pure ()) a δ)
    (safe : Composite.Secure d.c permit β)
    (s : ℕ) (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    let err := α + (δ + β)
    (D).protocol.Failure (F + (1-F) * γ) ∧
    (D).protocol.Private (ε + σ) ∧
    (D).task.Knowledge (pure ()) target err ∧
    ∃ r : Exchange.Relay.Reader D v.Seed, read _ (PrefixView.client D i w v) r ∧
      Exchange.Join.Logged D i w err s (PrefixView.reader D i w v r) :=
  ⟨changeFailure d e f F γ old cover localOk hf hg,
    changeOnSupport d e f ε σ privateOld cover localSim,
    changeKnowledge d adm keep permit f a target α δ β presentation prev next safe,
    addIssued d f adm keep a permit read α δ β i w v issuance prev next safe s cap⟩

/-- Only the honest marginal bounds come from the larger request. -/
theorem removeOne (F ε : ℝ≥0∞)
    (old : (install d e).protocol.Failure F) (privateOld : (install d e).protocol.Private ε)
    (cover : ∀ x pk v, d.task.relation () (x,pk) v → CoveredAt d e x pk v)
    (target : Exchange.PublicRules d) (i : Issue.Issuer d)
    (w : Issue.Wallet d i) (v : PrefixView.Exposure d i w)
    (α : ℝ≥0∞)
    (retained : Earlier d target.prover (Exchange.Family.acceptPublic d target) α)
    (projected : target.prover _ (PrefixView.client d i w v))
    (s : ℕ) (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    d.protocol.Failure F ∧ d.protocol.Private ε ∧
    d.task.Knowledge (pure ()) target α ∧
    ∃ r : PrefixView.Reader d i w, Exchange.Join.Logged d i w α s r := by
  obtain ⟨_,_,logged⟩ := selectedIssued d _ _ α retained i w v projected s cap
  exact ⟨removeFailure d e F old cover,removePrivacy d e ε privateOld cover,
    selected d target α retained,_,logged⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
