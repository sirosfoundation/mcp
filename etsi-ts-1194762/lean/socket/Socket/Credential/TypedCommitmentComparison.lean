-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedCompletenessTransfer
import Socket.Credential.TypedPluginSharp

/-! # Reusing one comparison of committed values

Both honest guarantees use a single old comparison for each new true input.
The commitments at unread slots may change. The cost is the distance of the
entire vector jointly with its public parameters. No old signing algorithm
or comparison witness is supplied to a simulator. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
open Issue
variable (d : Description) (k : Core d)
local notation "new" => (install d k)
local notation "headLaw" => coreSystem d.c k.verify k.prove

/-- Identify the real distance, in the order used by both transfer lemmas. -/
theorem selectedDistance (z : Stmt d) (old : d.PK) (m : Values d) (sig : d.A)
    (key : k.PK) (y : Visible.Witness new)
    (same : ∀ j l, m (z.committed (z.pick j l)) = y.1 (z.committed (z.pick j l))) :
    distance (law d z y.1 y.2.2) (law d z m y.2.2) = commitmentTV d z m y.1 := by
  let : MeasurableSpace (Projection d) := ⊤
  have E := measureETVDist_congr (baseLaw d z m y.2.2 old sig)
    (nextLaw d z y.1 y.2.2 k key y.2.1)
  exact (measureETVDist_comm (law d z y.1 y.2.2) (law d z m y.2.2)).trans
    (E.symm.trans (exactUnused d z m y.2.2 y.1 k old sig key y.2.1 same))

/-- Compare only signed positions the unchanged predicates use. Both real
inputs are valid at the same request, including the disclosed values. -/
theorem Reliability.bySelected (ε δ : ℝ≥0∞) (earlier : d.protocol.Failure ε)
    (safe : (headLaw).proof.Failure δ) (hide : d.c.PublicHiding)
    (cover : ∀ x key y, (new).task.relation () (x,key) y →
      ∃ old m sig, d.task.relation () (x,old) (m,sig,y.2.2) ∧
        ∀ j l, m (x.committed (x.pick j l)) = y.1 (x.committed (x.pick j l))) :
    (new).protocol.Failure (ε + δ) := by
  have H := Reliability.inheritAll d k ε δ 0 earlier safe (by
    intro x key y ok
    obtain ⟨old,m,sig,prior,same⟩ := cover x key y ok
    refine ⟨old,(m,sig,y.2.2),prior,?_⟩
    let : MeasurableSpace (Projection d) := ⊤
    have eq := sameSelected d x m y.2.2 y.1 k old sig key y.2.1 hide same
    have G := (baseLaw d x m y.2.2 old sig).symm.trans
      (eq.trans (nextLaw d x y.1 y.2.2 k key y.2.1))
    exact ((measureETVDist_eq_zero_iff _ _).mpr G.symm.evalDist_eq).le)
  simpa only [add_zero] using H

/-- A single comparison per input supplies both transfers. Only privacy
uses the simulator discrepancy ν. Neither bound needs a new assumption
on the correctness or simulation of an unchanged predicate. -/
theorem reuseComparison (g : PublicSampler.Law d) (h : PublicSampler.Law new)
    (F δc ε δp μ ν : ℝ≥0∞)
    (earlier : d.protocol.Failure F) (safe : (headLaw).proof.Failure δc)
    (privateOld : (PublicSampler.protocol d g).Private ε)
    (privateCore : (headLaw).proof.Private δp)
    (compare : ∀ x key y, (new).task.relation () (x,key) y →
      ∃ old m sig, d.task.relation () (x,old) (m,sig,y.2.2) ∧
        (∀ j l, m (x.committed (x.pick j l)) = y.1 (x.committed (x.pick j l))) ∧
        commitmentTV d x m y.1 ≤ μ ∧ distance (g.output x old) (h.output x key) ≤ ν) :
    (new).protocol.Failure (F + δc + μ) ∧
    (PublicSampler.protocol new h).Private (δp + (μ + ε + ν)) := by
  have observed : ∀ x key y, (new).task.relation () (x,key) y →
      ∃ old t, d.task.relation () (x,old) t ∧
        distance (law d x y.1 y.2.2) (law d x t.1 t.2.2) ≤ μ ∧
        distance (g.output x old) (h.output x key) ≤ ν := by
    intro x key y ok
    obtain ⟨old,m,sig,prior,same,cost,sim⟩ := compare x key y ok
    exact ⟨old,(m,sig,y.2.2),prior,
      (selectedDistance d k x old m sig key y same).trans_le cost,sim⟩
  refine ⟨Reliability.inheritAll d k F δc μ earlier safe ?_,
    Transfer.inheritAll d g k h δp ε μ ν privateCore privateOld observed⟩
  intro x key y ok
  obtain ⟨old,t,prior,cost,_⟩ := observed x key y ok
  exact ⟨old,t,prior,cost⟩

/-- For the installed dummy simulators and perfect public hiding, matching
selected positions suffices for both bounds. Unread positions are free. -/
theorem reuseSelected (F δc ε δp : ℝ≥0∞)
    (earlier : d.protocol.Failure F) (safe : (headLaw).proof.Failure δc)
    (privateOld : d.protocol.Private ε) (privateCore : (headLaw).proof.Private δp)
    (hide : d.c.PublicHiding)
    (cover : ∀ x key y, (new).task.relation () (x,key) y →
      ∃ old m sig, d.task.relation () (x,old) (m,sig,y.2.2) ∧
        ∀ j l, m (x.committed (x.pick j l)) = y.1 (x.committed (x.pick j l))) :
    (new).protocol.Failure (F + δc) ∧ (new).protocol.Private (δp + ε) :=
  ⟨Reliability.bySelected d k F δc earlier safe hide cover,
    Transfer.bySelected d k δp ε privateCore privateOld hide cover⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared
