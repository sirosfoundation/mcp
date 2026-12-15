-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedRelativeComposition
import Socket.Credential.TypedCoreTheorem

/-! # A credential swap with generator-dependent signing requests

The replacement core may use a different credential format, signing
oracle and private state. Its issuing program may use the common
commitment parameters. All local proof systems still face ordinary
single-component challenges. The new closure obligations concern the
specified projections and binding program. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
open Issue
variable (d : Description)

variable (k : Core d)
local notation "new" => (install d k)

variable (scheme : Issue.Issuer (install d k))
    (p : Issue.Wallet (install d k) scheme)
    (b : Issue.Relative.Generators (install d k) scheme p)
    (a : PrefixView.CoreRules (install d k))
    (u : RulesFor d)
    (joint : PublicRules (install d k))
    (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

local notation "bare" => (coreSystem d.c k.verify k.prove)
local notation "modules" => (pluginSystems d.c d.phi d.plugins)
local notation "protocol" => (system d.c k.verify d.phi k.prove d.plugins)
local notation "installed" => (links d.c k.verify d.phi k.prove d.plugins)
local notation "translated" => (internal d.c k.verify d.phi k.prove d.plugins joint)
local notation "prefix" => (Relative.coinsAt new scheme p b)

theorem substituteAfterGenerators (α δ₀ : ℝ≥0∞) (ε δ : Fin d.P → ℝ≥0∞) (β : ℝ≥0∞)
    (coreProof : Laws bare a α δ₀)
    (plugins : ∀ j, Laws (modules j) (u j) (ε j) (δ j))
    (closed : Composite.Closed protocol d.c installed (combine a u) translated permitted)
    (issued : Relative.Closed new scheme p prefix (combine a u) permitted)
    (hide : d.c.PublicHiding)
    (secure : Composite.Secure d.c permitted β)
    (s : ℕ)
    (calls : ∀ pk h, IsQueryBoundP (p.before pk h) (fun x => x.isRight = true) s) :
    (new).protocol.Complete ∧
    (new).task.Knowledge (pure ()) joint (α + (∑ j, ε j) + β) ∧
    (new).protocol.Private (δ₀ + ∑ j, δ j) ∧
    ∃ e : PrefixView.Reader new scheme p,
      (Prod.fst <$> PrefixView.audit new scheme p e =ᵈ Issue.play new scheme p) ∧
      Issue.win new scheme p ≤ PrefixView.failure new scheme p e ∧
      PrefixView.failure new scheme p e ≤
        α + (∑ j, ε j) + β + Issue.advantage new scheme p (PrefixView.core new scheme p e) ∧
      ∀ pk, IsQueryBoundP (Issue.forger new scheme p (PrefixView.core new scheme p e) pk)
        (fun x => x.isRight = true) s := by
  obtain ⟨complete,knowledge,privacy⟩ :=
    Typed.compose d.c k.verify d.phi k.prove d.plugins a u joint permitted
      d.dummy β α δ₀ ε δ coreProof plugins closed hide secure
  exact ⟨complete,knowledge,privacy,
    Relative.issuer new scheme p permitted β s b a u α ε issued
      coreProof.knowledge (fun j => (plugins j).knowledge) secure calls⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange
