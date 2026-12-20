-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Attribution.KeyedSplit
import Attribution.Draw
import DeviceBinding.SharpVecRegistration

/-! One public program on the existing nonzero-key signing challenge.
The registration rebuilds the layout, domain and policy using the issuer
point. Each residual is a test of the same returned value and log. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Drawn
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 420000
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

def schedule (c : Config L N D) : Schedule L N D k n Raw S :=
  ⟨(w c).1,(w c).2,cap⟩

noncomputable def program (publicConfig : Config L N D) :=
  let c := R.forIssuer publicConfig.issuer
  reporter c hash pm cyc (R.policy c) (schedule w cap c) encode P q

theorem calls (c : Config L N D) :
    IsQueryBoundP (program R hash pm w cap encode P q c) (fun u => u.isRight = true)
      (cap.issues + cap.corruptions) := by
  let i := R.forIssuer c.issuer
  exact call_bound i hash pm R.cyclic (R.policy i) (schedule w cap i) encode P q

noncomputable def atIssuer (u : BLSScalarˣ) :=
  Honest.Online.challenge (reg_ u) u (pol_ u) (program R hash pm w cap encode P q)

local notation "act_" u:arg => schedule w cap (reg_ u)
local notation "Client" => program R hash pm w cap encode P q
local notation "TrialAt" => atIssuer R hash pm w cap encode P q
local notation "Avg" => Trial.average drawₓ

theorem at_public (u : BLSScalarˣ) :
    Client (reg_ u) = reporter (reg_ u) hash pm cyc (pol_ u) (act_ u) encode P q :=
  rfl

theorem same_trial (u : BLSScalarˣ) :
    TrialAt u = Honest.Online.challenge (reg_ u) u (pol_ u)
      (fun _ => reporter (reg_ u) hash pm cyc (pol_ u) (act_ u) encode P q) := by
  unfold atIssuer Honest.Online.challenge
  rw [at_public]

abbrev Test (L N D k : ℕ) (T Raw : Type) :=
  Config L N D → BLSScalar → Scored L N D k T Raw → Prop

noncomputable def score (test : Test L N D k T Raw) :=
  Pr{let z ← R.sampled Client}[test (reg_ z.1) z.1 z.2]

local notation "Cost" => score R hash pm w cap encode P q
local notation "Whole" => (fun c x => ProviderWin c hash pm x encode)

theorem score_law (test : Test L N D k T Raw) :
    Cost test = Avg (fun u => Pr{let z ← TrialAt u}[test (reg_ u) u z]) := by
  let : MeasurableSpace BLSScalarˣ := ⊤
  unfold score Registration.sampled Trial.average
  rw [prEvent_bind_eq_lintegral_of_discrete]
  simp only [prEvent_map]
  rfl

noncomputable def bundled := Cost Whole

noncomputable def separateScores :=
  Cost (fun c x => PairForgery c hash pm x encode) +
    ((Cost (fun c _ => OpeningConflict c hash pm encode) +
      Cost (fun c _ => DateException c hash encode)) +
     (Cost (fun c _ => IssuerException c hash pm encode) +
      Cost (fun c _ => NumeratorException c hash pm encode)))

theorem bundled_law :
    bundled R hash pm w cap encode P q =
      Avg (fun u => risk (reg_ u) hash pm cyc u (pol_ u) (act_ u) encode P q) := by
  rw [bundled,score_law]
  unfold risk
  apply congrArg
  funext u
  rw [same_trial]

theorem separate_law :
    separateScores R hash pm w cap encode P q =
      Avg (fun u => splitLoss (reg_ u) hash pm u encode (TrialAt u)) := by
  simp only [separateScores,score_law,splitLoss,localLoss,coreExceptions,Trial.average_add]

theorem provider_le :
    bundled R hash pm w cap encode P q ≤ separateScores R hash pm w cap encode P q := by
  rw [bundled_law,separate_law]
  apply IssuerDraw.average_mono
  intro u
  unfold risk
  rw [← same_trial R hash pm w cap encode P q u]
  exact five_tests (reg_ u) hash pm u encode (TrialAt u) (R.setup u)

end DeviceBinding.SharpVec.WithPm.Mixed.Drawn
