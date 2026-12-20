-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedCoreRestore

/-! # Transporting privacy from a deployed composite to a replacement

For every true input the gap in the joint predicate projection is a
lower bound on the full simulation error. Adding only the local core
error gives an upper bound. This lets a second credential system reuse
a proof of the first system's privacy without new local privacy premises
on unchanged predicates or a fresh hiding proof for the commitments. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared.Transfer

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
open Issue
variable (d : Description) (g : PublicSampler.Law d)
    (z : Stmt d) (pk : d.PK) (w : Visible.Witness d)

local notation "CD" => coreSystem d.c d.verify d.core
local notation "valid" => d.task.relation () (z,pk) w

noncomputable def whole :=
  distance (d.protocol.honest () (z,pk) w) ((PublicSampler.protocol d g).fake () (z,pk))

noncomputable def predicates :=
  distance (law d z w.1 w.2.2) (projectedSampler d z g pk)

theorem necessary : predicates d g z pk w ≤ whole d g z pk w := by
  let : MeasurableSpace (Projection d) := ⊤
  refine (measureETVDist_congr (baseLaw d z w.1 w.2.2 pk w.2.1).symm
    EvalDistEq.rfl).trans_le ?_
  exact distance_map (view d) _ _

theorem sufficient (ok : valid) (δ : ℝ≥0∞) (safe : (CD).proof.Private δ) :
    whole d g z pk w ≤ δ + predicates d g z pk w := by
  let : MeasurableSpace (Visible.Full d) := ⊤
  refine (measureETVDist_congr EvalDistEq.rfl (Restore.simulated d z pk g)).trans_le ?_
  exact (measureETVDist_triangle _ (law d z w.1 w.2.2 >>= Restore.add d z pk) _).trans
    (add_le_add (Restore.rebuild d z pk w ok δ safe) (Session.postprocess _ _ _))

theorem sandwich (ok : valid) (δ : ℝ≥0∞) (safe : (CD).proof.Private δ) :
    predicates d g z pk w ≤ whole d g z pk w ∧
    whole d g z pk w ≤ δ + predicates d g z pk w :=
  ⟨necessary d g z pk w,sufficient d g z pk w ok δ safe⟩

variable (k : Core d) (h : PublicSampler.Law (install d k))
local notation "new" => (install d k)
local notation "headLaw" => coreSystem d.c k.verify k.prove

theorem inheritAt (key : k.PK) (y : Visible.Witness new)
    (ok : (new).task.relation () (z,key) y)
    (δ : ℝ≥0∞) (safe : (headLaw).proof.Private δ) :
    whole new h z key y ≤
      δ + (distance (law d z y.1 y.2.2) (law d z w.1 w.2.2) +
        whole d g z pk w + distance (g.output z pk) (h.output z key)) := by
  let : MeasurableSpace (Projection d) := ⊤
  refine (sufficient new h z key y ok δ safe).trans (add_le_add le_rfl ?_)
  rw [← afterSwap d z g pk k h key]
  refine (measureETVDist_triangle _ (projectedSampler d z g pk) _).trans (add_le_add ?_ le_rfl)
  exact (measureETVDist_triangle _ (law d z w.1 w.2.2) _).trans
    (add_le_add le_rfl (necessary d g z pk w))

/-- The witness in the earlier scheme is only a comparison witness.
No algorithm for issuing a credential in that scheme is needed. -/
theorem inheritAll (δ ε μ ν : ℝ≥0∞) (safe : (headLaw).proof.Private δ)
    (earlier : (PublicSampler.protocol d g).Private ε)
    (covered : ∀ x key y, (new).task.relation () (x,key) y →
      ∃ old t, d.task.relation () (x,old) t ∧
        distance (law d x y.1 y.2.2) (law d x t.1 t.2.2) ≤ μ ∧
        distance (g.output x old) (h.output x key) ≤ ν) :
    (PublicSampler.protocol new h).Private (δ + (μ + ε + ν)) := by
  rintro ⟨⟩ ⟨x,key⟩ y ok
  obtain ⟨old,t,prior,realCost,simCost⟩ := covered x key y ok
  refine (inheritAt d g x old t k h key y ok δ safe).trans ?_
  exact add_le_add le_rfl (add_le_add
    (add_le_add realCost (earlier () (x,old) t prior)) simCost)

def adapt (index : Stmt d → k.PK → d.PK) : PublicSampler.Law new where
  setup := g.setup
  generate u x key := g.generate u x (index x key)

/-- One old authenticator for the same vector suffices. The common
request, selected positions and predicate witnesses stay fixed. -/
theorem transport (index : Stmt d → k.PK → d.PK)
    (δ ε : ℝ≥0∞) (safe : (headLaw).proof.Private δ)
    (earlier : (PublicSampler.protocol d g).Private ε)
    (covered : ∀ x key y, (new).task.relation () (x,key) y →
      ∃ sig, d.verify (index x key) y.1 sig) :
    (PublicSampler.protocol new (adapt d g k index)).Private (δ + ε) := by
  have E := inheritAll d g k (adapt d g k index) δ ε 0 0 safe earlier (by
    intro x key y ok
    obtain ⟨sig,good⟩ := covered x key y ok
    exact ⟨index x key,(y.1,sig,y.2.2),⟨good,ok.2⟩,
      (distance_self _).le,(distance_self _).le⟩)
  simpa only [zero_add,add_zero] using E

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared.Transfer
