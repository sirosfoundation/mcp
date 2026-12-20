-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Attribution.KeyedBudget

/-! The interleaved keyed theorem under an actual uniform nonzero issuer
draw. Retain the same raw run, the entitled rows and the exact run count.
Either price the union directly or expose its five marginal payments. -/
namespace DeviceBinding.IssuerDraw
open OracleComp OracleSpec ENNReal MeasureTheory AcceptedTranscript.G9.Sampled
theorem timed_le {K : Type} {W : K → Type} (d : ProbComp K)
    (f : ∀ k, ProbComp (W k × ℕ)) (B : ∀ k, W k × ℕ → Prop) (b : K → ℝ≥0∞)
    (per : ∀ k, Pr{let z ← f k}[B k z] ≤ b k) :
    Pr{let z ← retained d f}[B z.1.1 (z.1.2,z.2)] ≤ Trial.average d b := by
  let : MeasurableSpace K := ⊤
  unfold retained Trial.average
  rw [prEvent_bind_eq_lintegral_of_discrete]
  simp only [prEvent_map]
  exact lintegral_mono per
end DeviceBinding.IssuerDraw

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

noncomputable def keptAt (u : BLSScalarˣ) :=
  Mixed.retained (reg_ u) hash pm cyc u (pol_ u) (act_ u) encode P q
noncomputable def sentAt (u : BLSScalarˣ) :=
  Mixed.original (reg_ u) hash pm cyc u (pol_ u) (act_ u) encode P

local notation "Runs" => keptAt R hash pm w cap encode P q
local notation "Sent" => sentAt R hash pm w cap encode P
local notation "K" => IssuerDraw.retained drawₓ Runs
local notation "O" => IssuerDraw.observed drawₓ Sent
local notation "Pay" => budget R hash pm w cap q T

abbrev Receipt (L N D k n : ℕ) (Raw T : Type) :=
  (Mixed.Audit L N D k n Raw × Log L Raw) × T × WithPm.Out L N D k

def records (pmWidth : ℕ) (u : BLSScalarˣ) (z : Receipt L N D pmWidth n Raw T) : Prop :=
  z.1.2 = rows (reg_ u) (pol_ u) z.1.1.2 ∧
  MultiUser.Proven (sign (reg_ u) u (pol_ u)) z.1.1.2 ∧
  ∀ r ∈ z.1.2, Logged (reg_ u) u (pol_ u) r.raw r.input.1 r

def validSeeds := ∀ u : BLSScalarˣ, AdmitsSeeds (reg_ u) pm (pol_ u)
def limited := ∀ (u : BLSScalarˣ) st j,
  IsQueryBoundP (P (reg_ u) st j) (· matches .inr _) q

variable [Fintype T]
def Guarantees (term : ℝ≥0∞) : Prop :=
  ((fun r => (⟨r.1.1,Blocks.project (r.1.2,r.2)⟩ :
    Σ _ : BLSScalarˣ, Receipt L N D k n Raw T)) <$> K =ᵈ O) ∧
  (∀ z ∈ support O, records R k z.1 z.2) ∧
  Pr{let r ← K}[Miss (reg_ r.1.1) hash pm r.1.1 encode
    (Exposure.erase (r.1.2,r.2))] ≤ Pay term ∧
  Pr{let z ← O}[Unsupported (reg_ z.1) hash pm z.1 encode (z.2.1.2,z.2.2)] ≤ Pay term ∧
  Pr{let z ← O}[freshFinal encode z.2.1.1 z.2.2.1 z.2.2.2 ∧
    Unsupported (reg_ z.1) hash pm z.1 encode (z.2.1.2,z.2.2)] ≤ Pay term ∧
  (∀ c, IsQueryBoundP (Client c) (fun u => u.isRight = true)
    (cap.issues + cap.corruptions)) ∧
  contact R hash pm w cap ≤ exposureLimit cap ∧
  expRuns K ≤ (q : ℝ≥0∞) + 9 ∧
  ∀ (u : BLSScalarˣ) st t j, expRuns (Blocks.attempts (setting (reg_ u) (encode j) hash pm)
    slots (key (reg_ u) (encode j) hash pm) t (P (reg_ u) st j) q) ≤ (q : ℝ≥0∞) + 9

local notation "Result" => Guarantees R hash pm w cap encode P q

private theorem combine (seeds : validSeeds R pm) (inj : Function.Injective encode)
    (limit : limited R P q) (term : ℝ≥0∞) (pay : Avg (fun u => At_ u) ≤ Pay term) :
    Result term := by
  have H := fun u : BLSScalarˣ => Mixed.afterInterleaved (reg_ u) hash pm cyc u
    (pol_ u) (act_ u) encode P q (R.setup u) (seeds u) inj (limit u)
  refine ⟨IssuerDraw.original drawₓ Runs Sent (fun _ z => (z.1,z.2.1,z.2.2.1))
      (fun u => (H u).1),?_,?_,?_,?_,calls R hash pm w cap encode P q,?_,
    IssuerDraw.runs drawₓ Runs _ (fun u => (H u).2.2.2.2.2.2.2.1),
    fun u => (H u).2.2.2.2.2.2.2.2⟩
  · intro z hz
    rw [IssuerDraw.observed,mem_support_bind_iff] at hz
    obtain ⟨u,_,hu⟩ := hz
    rw [support_map] at hu
    obtain ⟨y,hy,rfl⟩ := hu
    exact (H u).2.1 y hy
  · exact (IssuerDraw.timed_le drawₓ Runs
      (fun u z => Miss (reg_ u) hash pm u encode (Exposure.erase z))
      _ (fun u => (H u).2.2.1)).trans pay
  · exact (IssuerDraw.observed_le drawₓ Sent
      (fun u z => Unsupported (reg_ u) hash pm u encode (z.1.2,z.2))
      _ (fun u => (H u).2.2.2.1)).trans pay
  · exact (IssuerDraw.observed_le drawₓ Sent
      (fun u z => freshFinal encode z.1.1 z.2.1 z.2.2 ∧
        Unsupported (reg_ u) hash pm u encode (z.1.2,z.2))
      _ (fun u => (H u).2.2.2.2.1)).trans pay
  · exact (IssuerDraw.average_mono drawₓ
      (f := fun u => Prev_ u) (g := fun _ => exposureLimit cap)
      (fun u => (H u).2.2.2.2.2.2.1)).trans (IssuerDraw.average_const_le _ _)

theorem afterInterleavedSampled (seeds : validSeeds R pm)
    (inj : Function.Injective encode) (limit : limited R P q) : Result BaseRisk :=
  combine R hash pm w cap encode P q seeds inj limit _ (average_bound R hash pm w cap encode P q)

theorem afterInterleavedSampledSplit (seeds : validSeeds R pm)
    (inj : Function.Injective encode) (limit : limited R P q) : Result Separated :=
  combine R hash pm w cap encode P q seeds inj limit _
    ((average_bound R hash pm w cap encode P q).trans (split_le R hash pm w cap encode P q))

end DeviceBinding.SharpVec.WithPm.Mixed.Drawn
