-- SPDX-License-Identifier: Apache-2.0
import Proofs.Reuse.Restoration
import Bridges.StatementCorrespondence.ReplaceCore

/-! A changed core retains the joint predicate observation. Core-specific
facts used here concern the projection, local rejection and the effect
of appending the actual credential method at the commitment vector. -/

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

open Shared
variable (d : Description) (g : PublicSampler.Law d) (x : Stmt d) (pk : d.PK)
    (w : Visible.Witness d)

def full : Spec.Observation (Visible.Full d) :=
  (Bridges.view (PublicSampler.protocol d g)).observe () (x,pk) w

def predicates : Spec.Observation (Projection d) :=
  ⟨Shared.law d x w.1 w.2.2,projectedSampler d x g pk,Reliability.rejected d x⟩

theorem projectCore :
    (full d g x pk w).Projects (predicates d g x pk w) (Exchange.view d) :=
  ⟨baseLaw d x w.1 w.2.2 pk w.2.1,EvalDistEq.rfl,fun _ bad good => bad good.2⟩

local notation "headLaw" => coreSystem d.c d.verify d.core
theorem restoreCore (ok : d.task.relation () (x,pk) w) (γ δ : ℝ≥0∞)
    (safe : (headLaw).proof.Failure γ) (privateCore : (headLaw).proof.Private δ) :
    (full d g x pk w).risk ≤ (predicates d g x pk w).risk + γ ∧
    (full d g x pk w).error ≤ δ + (predicates d g x pk w).error := by
  refine Proofs.Observation.restore (projectCore d g x pk w)
    (Restore.add d x pk) (Restore.simulated d x pk g)
    (Restore.rebuild d x pk w ok δ privateCore) ?_
  refine le_trans ?_ (Reliability.coreFailure d x pk w ok γ safe)
  apply prEvent_mono
  intro t bad good
  exact bad.1 ⟨good,not_not.mp bad.2⟩

variable (k : Core d) (h : PublicSampler.Law (install d k))
local notation "D" => (install d k)
local notation "bare" => coreSystem d.c k.verify k.prove

theorem swap (F γ ε δ μ ν : ℝ≥0∞)
    (old : d.protocol.Failure F) (safe : (bare).proof.Failure γ)
    (privateOld : (PublicSampler.protocol d g).Private ε)
    (privateCore : (bare).proof.Private δ)
    (cover : (CoreChange.questions d k g h).Cover μ ν)
    (z : Stmt d) (key : k.PK) (y : Visible.Witness D)
    (ok : (D).task.relation () (z,key) y) :
    (full D h z key y).risk ≤ F + γ + μ ∧
    (full D h z key y).error ≤ δ + (μ + ε + ν) := by
  obtain ⟨prev,t,pay,cost,valid,agree,sim,budget,fee⟩ :=
    (CoreChange.cover_iff d k g h μ ν).mp cover z key y ok
  have realFee := (affectedLaw d k z t y pay cost prev key valid ok agree sim).trans budget
  have simFee := (afterSwap d z g prev k h key).trans_le fee
  obtain ⟨rf,pf⟩ := Proofs.Observation.retained (predicates D h z key y)
    (projectCore d g z prev t) (fun _ bad => bad) realFee simFee
    (old () (z,prev) t valid) (privateOld () (z,prev) t valid)
  obtain ⟨hl,hr⟩ := restoreCore D h z key y ok γ δ safe privateCore
  rw [add_right_comm F γ μ]
  exact ⟨hl.trans (add_le_add rf le_rfl),hr.trans (add_le_add le_rfl pf)⟩

/-- One eligible comparison for the same public request. No simulator is used. -/
theorem failureAlone (ε δ μ : ℝ≥0∞)
    (earlier : d.protocol.Failure ε) (safe : (bare).proof.Failure δ)
    (compare : ∀ x key y, (D).task.relation () (x,key) y →
      ∃ old t, d.task.relation () (x,old) t ∧
        distance (law d x y.1 y.2.2) (law d x t.1 t.2.2) ≤ μ) :
    (D).protocol.Failure (ε + δ + μ) := by
  rintro ⟨⟩ ⟨x,key⟩ y ok
  obtain ⟨old,t,prior,cost⟩ := compare x key y ok
  refine Proofs.Observation.failureOnly (reject := Reliability.rejected d x)
    (bad := fun z : Visible.Full d => ¬ d.task.check () z.1 (x,old) z.2)
    (baseLaw d x t.1 t.2.2 old t.2.1) (fun _ bad good => bad good.2)
    (baseLaw D x y.1 y.2.2 key y.2.1) ?_ (earlier () (x,old) t prior) cost
  refine le_trans ?_ (Reliability.coreFailure D x key y ok δ safe)
  apply prEvent_mono
  intro z bad good
  exact bad.1 ⟨good,not_not.mp bad.2⟩

/-- The comparison does not require successful verification or completeness. -/
theorem privacyAlone (δ ε μ ν : ℝ≥0∞) (safe : (bare).proof.Private δ)
    (earlier : (PublicSampler.protocol d g).Private ε)
    (covered : ∀ x key y, (D).task.relation () (x,key) y →
      ∃ old t, d.task.relation () (x,old) t ∧
        distance (law d x y.1 y.2.2) (law d x t.1 t.2.2) ≤ μ ∧
        distance (g.output x old) (h.output x key) ≤ ν) :
    (PublicSampler.protocol D h).Private (δ + (μ + ε + ν)) := by
  rintro ⟨⟩ ⟨x,key⟩ y ok
  obtain ⟨old,t,prior,realCost,simCost⟩ := covered x key y ok
  exact Proofs.Observation.privacyOnly
    (baseLaw d x t.1 t.2.2 old t.2.1) EvalDistEq.rfl
    (Restore.add D x key) (Restore.simulated D x key h)
    (Restore.rebuild D x key y ok δ safe)
    (earlier () (x,old) t prior) realCost ((afterSwap d x g old k h key).trans_le simCost)

end
end Bridges.HonestEdit
