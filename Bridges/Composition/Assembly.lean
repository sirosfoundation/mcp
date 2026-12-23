-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Bridges.Composition.Honest
import Bridges.Composition.Knowledge
import Bridges.StatementCorrespondence.Composition

/-! Initial composition on the selected roles. The two programs can
require different readers. Neither is chosen after seeing a sample. -/

namespace Bridges.Finite
open OracleComp OracleSpec ENNReal MeasureTheory
open Socket.Credential Socket.Credential.Disclosure.Abstract
open Socket.Credential.Disclosure.Abstract.Selected.Side
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange
open Independent Issue Exchange.Relay
attribute [local instance] Description.msgEq
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section

open Selection
variable (d : Description) {n : ℕ} (ρ : Fin n → Fin d.P)
local notation "D" => (Selection.select d ρ)
variable (k : Exchange.Core (Selection.select d ρ))
local notation "new" => (Exchange.install D k)
variable (scheme : Issue.Issuer (Exchange.install (Selection.select d ρ) k))
    (p : Issue.Wallet (Exchange.install (Selection.select d ρ) k) scheme)
    (b : Issue.Early (Exchange.install (Selection.select d ρ) k) scheme p)
    (a : PrefixView.CoreRules (Exchange.install (Selection.select d ρ) k))
    (u : RulesFor d)
    (joint : PublicRules (Exchange.install (Selection.select d ρ) k))
    (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

local notation "bare" => (coreSystem d.c k.verify k.prove)
local notation "modules" => (pluginSystems d.c d.phi d.plugins)
local notation "protocol" => (system d.c k.verify (Description.phi D) k.prove (Description.plugins D))
local notation "installed" => (links d.c k.verify (Description.phi D) k.prove (Description.plugins D))
local notation "translated" => (internal d.c k.verify (Description.phi D) k.prove (Description.plugins D) joint)
local notation "prefix" => (PrefixView.early new scheme p b)
local notation "laws" => (combine a (Selection.rules d ρ u))

local notation "dataAt" => (Bridges.Composition.instanceData d ρ k scheme p b a u joint permitted)

theorem assemble (α δ₀ : ℝ≥0∞) (ε δ : Fin d.P → ℝ≥0∞) (β : ℝ≥0∞) (s : ℕ) :
    Spec.Composition ρ dataAt α δ₀ ε δ β s := by
  intro coreProof plugins closed issued hide secure calls
  have loc : ∀ j, (method (modules (ρ j)) (u (ρ j))).Laws (ε (ρ j)) (δ (ρ j)) :=
    fun j => plugins (ρ j) ⟨j,rfl⟩
  have hc := (Bridges.Composition.public_iff d ρ k scheme p b a u joint permitted).mp closed
  have hi := (Bridges.Composition.issuance_iff d ρ k scheme p b a u joint permitted).mp issued
  have pub := publicKnowledge new a (Selection.rules d ρ u) permitted α (ε ∘ ρ)
    coreProof.2.1 (fun j => (loc j).2.1) β secure joint hc
  obtain ⟨r,_,orig,_,low,high,cost⟩ := issuedKnowledge new a (Selection.rules d ρ u)
    permitted α (ε ∘ ρ) coreProof.2.1 (fun j => (loc j).2.1) β secure scheme p prefix hi s calls
  exact ⟨perfect new coreProof.1 (fun j => (loc j).1),pub,
    privateView new δ₀ (δ ∘ ρ) coreProof.2.2 (fun j => (loc j).2.2) hide,
    ⟨_,orig,low,high,cost⟩⟩

end
end Bridges.Finite
