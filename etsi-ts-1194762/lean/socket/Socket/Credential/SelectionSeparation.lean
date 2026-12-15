-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SelectionCore

/-! # A separation using the actual typed composition

Adding one public observation to the credential proof preserves the
local knowledge and completeness bounds under projection. The new
simulation loss for each fixed input is at most the old loss plus
the largest point mass of the public label. If the context can name
any label, a single setup-dependent request on a fixed eligible pair
with different bits nevertheless yields distance one. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.SelectionTest

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Individual
attribute [local instance] Description.msgEq
open Issue
variable (d : Description) {I : Type} [DecidableEq I]
    (seed : ProbComp I) (label : d.Context → I) (bit : Values d → Bool)

local notation "K" => (alt d seed label bit)
local notation "D" => (Exchange.install d (alt d seed label bit))

variable (pair : Collusion.Query d) (ctx : I → d.Context)
    (r : PrefixView.CoreRules d) (r' : PrefixView.CoreRules (Exchange.install d (alt d seed label bit)))
    (u : RulesFor d) (joint : Exchange.PublicRules (Exchange.install d (alt d seed label bit)))
    (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

local notation "old" => (coreSystem d.c d.verify d.core)
local notation "modules" => (pluginSystems d.c d.phi d.plugins)
local notation "protocol" => (system d.c d.verify d.phi (Exchange.Core.prove K) d.plugins)
local notation "installed" => (links d.c d.verify d.phi (Exchange.Core.prove K) d.plugins)
local notation "translated" => (internal d.c d.verify d.phi (Exchange.Core.prove K) d.plugins joint)

theorem separation (α δ₀ : ℝ≥0∞) (ε δ : Fin d.P → ℝ≥0∞) (β η : ℝ≥0∞)
    (coreProof : Laws old r α δ₀)
    (plugins : ∀ j, Laws (modules j) (u j) (ε j) (δ j))
    (ok : Closure seed r r')
    (closed : Composite.Closed protocol d.c installed (combine r' u) translated permitted)
    (hide : d.c.PublicHiding)
    (secure : Composite.Secure d.c permitted β)
    (rare : ∀ i, Pr{let j ← seed}[j = i] ≤ η)
    (names : Function.RightInverse ctx label)
    (diff : ∀ b, bit (pair.holder b).1 = b) :
    (D).protocol.Complete ∧
    (D).task.Knowledge (pure ()) joint (α + (∑ j, ε j) + β) ∧
    (D).protocol.Private ((η + δ₀) + ∑ j, δ j) ∧
    Session.tv (distribution d seed label bit pair ctx false)
      (distribution d seed label bit pair ctx true) = 1 := by
  have H := laws seed (fun x => label x.context.1) (fun w => bit w.1) d.core (credential d.c d.verify) r r' α δ₀ η rare ok coreProof
  obtain ⟨complete,knowledge,privacy⟩ :=
    Typed.compose d.c d.verify d.phi (K).prove d.plugins r' u joint permitted
      d.dummy β α (η+δ₀) ε δ H plugins closed hide secure
  exact ⟨complete,knowledge,privacy,separated d seed label bit pair ctx names diff⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.SelectionTest
