-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Attribution.KeyedProvider

/-! No change in signing or replay budgets on averaging. Each installation
uses the same caps, with the controller chosen using the public configuration. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Drawn
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

open DeviceBinding.AcceptedTranscript.G9.Sampled MeasureTheory

variable {L N D k n : ℕ} {Raw S T : Type}
  (R : Registration L N D Raw) (hash : Digest L N D)
  (pm : PolynomialPseudonymPortConfig N k)
  [DecidableEq (Address L N D)] [SampleableType T]
  (w : Config L N D → List (Action L N D k n Raw S) × S) (cap : Port.Caps)
  (encode : T → PluginNonce)
  (P : Config L N D → S → T →
    OracleComp (ProverSpec (Hash L N D) FieldWord) (Submission L N D k)) (q : ℕ)

local notation "drawₓ" => DeviceBinding.SharpVec.Honest.Online.keys
local notation "reg_" u:arg => Registration.parameters R u
local notation "pol_" u:arg => Registration.policy R (reg_ u)
local notation "cyc" => Registration.cyclic R
local notation "act_" u:arg => schedule w cap (reg_ u)
local notation "Client" => program R hash pm w cap encode P q
local notation "TrialAt" => atIssuer R hash pm w cap encode P q
local notation "Avg" => Trial.average drawₓ
local notation "BaseRisk" => bundled R hash pm w cap encode P q
local notation "Separated" => separateScores R hash pm w cap encode P q
local notation "Prev_" u:arg => before (reg_ u) hash pm cyc u (pol_ u) (act_ u)
local notation "Prior" => Avg (fun u => Prev_ u)
local notation "At_" u:arg => Mixed.bound (reg_ u) hash pm cyc u (pol_ u) (act_ u) encode P q

noncomputable def contact := Prior

noncomputable def exposureLimit :=
  ((cap.shows * cap.reads + 4 * cap.shows.choose 2 : ℕ) : ℝ≥0∞) / blsOrder

variable [Fintype T]
noncomputable def fixed (Nonce : Type) [Fintype Nonce] :=
  ((cap.reads + 4 * cap.shows : ℕ) : ℝ≥0∞) / Fintype.card Nonce +
    ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord

noncomputable def budget (Nonce : Type) [Fintype Nonce] (term : ℝ≥0∞) :=
  fixed cap q Nonce + (term + ((cap.corruptions : ℝ≥0∞) / blsOrder + contact R hash pm w cap))

theorem average_bound :
    Avg (fun u => At_ u) ≤ budget R hash pm w cap q T BaseRisk := by
  let C := (cap.corruptions : ℝ≥0∞) / blsOrder
  let G := fun u : BLSScalarˣ => risk (reg_ u) hash pm cyc u (pol_ u) (act_ u) encode P q
  have E : ∀ u : BLSScalarˣ, At_ u = fixed cap q T + (G u + (C + Prev_ u)) := by
    intro u
    unfold Mixed.bound fee
    rw [← mul_div_assoc,mul_one]
    rfl
  change _ ≤ fixed cap q T + (BaseRisk + (C + Prior))
  rw [bundled_law]
  simp only [E,Trial.average_add]
  exact add_le_add (IssuerDraw.average_const_le _ _)
    (add_le_add le_rfl (add_le_add (IssuerDraw.average_const_le _ _) le_rfl))

theorem split_le :
    budget R hash pm w cap q T BaseRisk ≤ budget R hash pm w cap q T Separated :=
  add_le_add le_rfl (add_le_add (provider_le R hash pm w cap encode P q) le_rfl)

end DeviceBinding.SharpVec.WithPm.Mixed.Drawn
