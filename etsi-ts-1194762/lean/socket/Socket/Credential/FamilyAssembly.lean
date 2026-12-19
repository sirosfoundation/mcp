-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilySelection

/-! A selected library can be used after a core change, an omission,
an addition or a substitution. Reader and binding eligibility are checked
for the final installation. An earlier whole guarantee is not required. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Selection
open Independent OracleComp OracleSpec ENNReal MeasureTheory Issue Exchange.Family
set_option maxHeartbeats 2400000
attribute [local instance] Description.msgEq

variable (d : Description) {n : ℕ} (ρ : Fin n → Fin d.P)
open Exchange
local notation "D" => (select d ρ)
variable (k : Exchange.Core (select d ρ))
local notation "new" => (Exchange.install D k)
variable (scheme : Issue.Issuer (Exchange.install (select d ρ) k))
    (p : Issue.Wallet (Exchange.install (select d ρ) k) scheme)
    (b : Issue.Early (Exchange.install (select d ρ) k) scheme p)
    (a : PrefixView.CoreRules (Exchange.install (select d ρ) k))
    (u : RulesFor d)
    (joint : PublicRules (Exchange.install (select d ρ) k))
    (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

local notation "bare" => (coreSystem d.c k.verify k.prove)
local notation "modules" => (pluginSystems d.c d.phi d.plugins)
local notation "protocol" => (system d.c k.verify (Description.phi D) k.prove (Description.plugins D))
local notation "installed" => (links d.c k.verify (Description.phi D) k.prove (Description.plugins D))
local notation "translated" => (internal d.c k.verify (Description.phi D) k.prove (Description.plugins D) joint)
local notation "prefix" => (PrefixView.early new scheme p b)

theorem assemble (α δ₀ : ℝ≥0∞) (ε δ : Fin d.P → ℝ≥0∞) (β : ℝ≥0∞)
    (coreProof : Laws bare a α δ₀)
    (plugins : ∀ j, j ∈ Set.range ρ → Laws (modules j) (u j) (ε j) (δ j))
    (closed : Composite.Closed protocol d.c installed (combine a (rules d ρ u)) translated permitted)
    (issued : PrefixView.Closed new scheme p prefix (combine a (rules d ρ u)) permitted)
    (hide : d.c.PublicHiding)
    (secure : Composite.Secure d.c permitted β)
    (s : ℕ)
    (calls : ∀ pk h, IsQueryBoundP (p.before pk h) (fun x => x.isRight = true) s) :
    (new).protocol.Complete ∧
    (new).task.Knowledge (pure ()) joint (α + (∑ j, ε (ρ j)) + β) ∧
    (new).protocol.Private (δ₀ + ∑ j, δ (ρ j)) ∧
    ∃ e : PrefixView.Reader new scheme p,
      (Prod.fst <$> PrefixView.audit new scheme p e =ᵈ Issue.play new scheme p) ∧
      Issue.win new scheme p ≤ PrefixView.failure new scheme p e ∧
      PrefixView.failure new scheme p e ≤
        α + (∑ j, ε (ρ j)) + β + Issue.advantage new scheme p (PrefixView.core new scheme p e) ∧
      ∀ pk, IsQueryBoundP (Issue.forger new scheme p (PrefixView.core new scheme p e) pk)
        (fun x => x.isRight = true) s := by
  exact Exchange.substitute D k scheme p b a (rules d ρ u) joint permitted
    α δ₀ (ε ∘ ρ) (δ ∘ ρ) β coreProof (fun i => plugins (ρ i) ⟨i,rfl⟩)
    closed issued hide secure s calls

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Selection
