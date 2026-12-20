-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixSelective

/-! # A common budget for selective changes and the target core -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

variable (d : Description) (k : Core d)
local notation "Nw" => (install d k)
local notation "headLaw" => coreSystem d.c k.verify k.prove

theorem partialReuse (g : PublicSampler.Law d) (h : PublicSampler.Law Nw)
    (F δc ε δp μ ν : ℝ≥0∞)
    (earlier : d.protocol.Failure F) (safe : (headLaw).proof.Failure δc)
    (privateOld : (PublicSampler.protocol d g).Private ε)
    (privateCore : (headLaw).proof.Private δp)
    (cover : ∀ x key y, (Nw).task.relation () (x,key) y →
      ∃ old t pay δ, d.task.relation () (x,old) t ∧
        Agrees d x t.1 t.2.2 y.1 y.2.2 pay ∧ Simulates d pay δ ∧
        Pays d pay δ + commitmentTV d x t.1 y.1 + Pays d pay δ ≤ μ ∧
        distance (g.output x old) (h.output x key) ≤ ν) :
    (Nw).protocol.Failure (F + δc + μ) ∧
    (PublicSampler.protocol Nw h).Private (δp + (μ + ε + ν)) := by
  have observed : ∀ x key y, (Nw).task.relation () (x,key) y →
      ∃ old t, d.task.relation () (x,old) t ∧
        distance (law d x y.1 y.2.2) (law d x t.1 t.2.2) ≤ μ ∧
        distance (g.output x old) (h.output x key) ≤ ν := by
    intro x key y ok
    obtain ⟨old,t,pay,δ,valid,agree,sim,cost,fee⟩ := cover x key y ok
    exact ⟨old,t,valid,(affectedLaw d k x t y pay δ old key valid ok agree sim).trans cost,fee⟩
  refine ⟨Reliability.inheritAll d k F δc μ earlier safe ?_,
    Transfer.inheritAll d g k h δp ε μ ν privateCore privateOld observed⟩
  intro x key y ok
  obtain ⟨old,t,prior,cost,_⟩ := observed x key y ok
  exact ⟨old,t,prior,cost⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared
