-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Reuse.Restoration
import Bridges.StatementCorrespondence.Edits

/-! Addition and replacement restore one predicate on existing slots.
The retained view contains the entire previous packet. The opening
tape used to prove the local comparison is absent from the simulator. -/

namespace Bridges.HonestEdit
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

open Increment Shared
variable (d : Description) (e : Extra d)
local notation "D" => (Increment.install d e)

def packet (x : Stmt d) (pk : d.PK) (w : Visible.Witness d) :
    Spec.Observation (Visible.Full d) :=
  (Bridges.view d.protocol).observe () (x,pk) w

variable (x : Stmt (Increment.install d e)) (pk : d.PK)
    (w : Visible.Witness (Increment.install d e))
local notation "allObs" => (packet D x pk w)
local notation "oldObs" => (packet d (prior d e x) pk (before d e w))

theorem projectPredicate : (allObs).Projects oldObs (Increment.erase d e) :=
  ⟨projection d e x pk w,erased_fake d e x pk,
    fun t bad good => bad ((pass_iff d e x pk t).mp good).1⟩

theorem restorePredicate (ok : (D).task.relation () (x,pk) w)
    (F γ ε σ : ℝ≥0∞) (hf : F ≤ 1) (hg : γ ≤ 1)
    (safe : FailureOn d e γ) (sim : PrivateOn d e σ)
    (old : (oldObs).risk ≤ F) (priv : (oldObs).error ≤ ε) :
    (allObs).risk ≤ F + (1-F) * γ ∧ (allObs).error ≤ ε + σ := by
  have localLaw : Spec.distance (allObs).real ((oldObs).real >>= Increment.add d e x) ≤ σ := by
    refine Proofs.Observation.rebuild (x := allObs) (y := oldObs)
      (showOld d e x w) (start d e x pk w) (real d e x w) (Increment.add d e x)
      (real_law d e x pk w) (start_law d e x pk w) ?_
    intro t ht
    have hu : t.1 ∈ support d.c.setup := by
      simp only [start,mem_support_bind_iff,mem_support_pure_iff] at ht
      obtain ⟨u,hu,r,_,a,_,b,_,h⟩ := ht
      subst t
      exact hu
    let j : Fin (d.P+1) := 0
    let v := showOld d e x w t
    exact (Proofs.Products.distance_map (insert d e v) _ _).trans
      (sim t.1 hu (predicateInput x j v.2.1) (evidence D x w.1 w.2.2 t.2.1 j)
        ⟨fun _ => rfl,ok.2.2 j⟩)
  have both := Proofs.Observation.restore (γ := (1 - (oldObs).risk) * γ)
    (projectPredicate d e x pk w) (Increment.add d e x) (standard_law d e x pk) localLaw
    (by
      refine le_trans ?_ (additional d e x pk w ok γ safe)
      apply prEvent_mono
      intro t bad
      have kept : keptPass d e x pk t := not_not.mp bad.2
      exact ⟨fun yes => bad.1 ((pass_iff d e x pk t).mpr ⟨kept,yes⟩),kept⟩)
  rw [add_comm ε σ]
  exact ⟨both.1.trans (Proofs.Observation.conditional old hf hg),both.2.trans
    (add_le_add le_rfl priv)⟩

theorem discard (z : Stmt d) (key : d.PK) (v : Visible.Witness d)
    (cover : CoveredAt d e z key v) (F ε : ℝ≥0∞)
    (safe : (D).protocol.Failure F) (priv : (D).protocol.Private ε) :
    (packet d z key v).risk ≤ F ∧ (packet d z key v).error ≤ ε := by
  obtain ⟨y,t,ok,rfl,rfl⟩ := cover
  obtain ⟨a,b⟩ := Proofs.Observation.project (projectPredicate d e y key t)
  exact ⟨a.trans (safe () (y,key) t ok),b.trans (priv () (y,key) t ok)⟩

end
end Bridges.HonestEdit
