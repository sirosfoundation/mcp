-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Verify.Recovery

/-! A single public strategy receives a rebuilt registration at a fresh
issuer point. Only the provider interprets verification nodes. The
five tests all use this exact signing-and-verification experiment. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

open DeviceBinding.AcceptedTranscript.G9.Sampled MeasureTheory

structure Limits extends Port.Caps where
  checks : ℕ

variable {L N D k n users : ℕ} {Raw S T : Type}
  (R : Registration L N D Raw) (hash : Digest L N D)
  (pm : PolynomialPseudonymPortConfig N k)
  [DecidableEq (Address L N D)] [SampleableType T]
  (w : Config L N D → (Fin n → Fin users) × List (Move L N D k n users Raw S) × S) (cap : Limits)
  (encode : T → PluginNonce)
  (P : Config L N D → S → T →
    OracleComp (ProverSpec (Hash L N D) FieldWord) (Submission L N D k)) (q : ℕ)

local notation "drawₓ" => DeviceBinding.SharpVec.Honest.Online.keys
local notation "reg_" u:arg => Registration.parameters R u
local notation "pol_" u:arg => Registration.policy R (reg_ u)
local notation "cyc" => Registration.cyclic R

def schedule (c : Config L N D) : Agenda L N D k n users Raw S :=
  ⟨(w c).1,(w c).2.1,(w c).2.2,cap.toCaps,cap.checks⟩

noncomputable def program (publicConfig : Config L N D) :=
  let c := R.forIssuer publicConfig.issuer
  publicPlan c pm (R.policy c) (schedule w cap c) P

omit [SampleableType T] in
theorem calls (c : Config L N D) :
    Code.budget (program R pm w cap P c).service (cap.issues + cap.corruptions) cap.checks := by
  let i := R.forIssuer c.issuer
  exact call_bound i pm (R.policy i) (schedule w cap i)

noncomputable def atIssuer (u : BLSScalarˣ) :=
  Eager.trial (reg_ u) hash pm cyc u (pol_ u) encode q (program R pm w cap P)

local notation "act_" u:arg => schedule w cap (reg_ u)
local notation "Client" => program R pm w cap P
local notation "TrialAt" => atIssuer R hash pm w cap encode P q
local notation "Avg" => Trial.average drawₓ

omit [SampleableType T] in
theorem at_public (u : BLSScalarˣ) :
    Client (reg_ u) = publicPlan (reg_ u) pm (pol_ u) (act_ u) P :=
  rfl

theorem same_trial (u : BLSScalarˣ) :
    TrialAt u = Eager.trial (reg_ u) hash pm cyc u (pol_ u) encode q
      (fun _ => publicPlan (reg_ u) pm (pol_ u) (act_ u) P) := by
  unfold atIssuer Eager.trial
  rw [at_public]


noncomputable def sampled (strategy : Config L N D → ClientPlan L N D k Raw S T) :
    ProbComp (BLSScalarˣ × (T × Saved L N D k) × Log L Raw) := do
  let u ← drawₓ
  Prod.mk u <$> Eager.trial (reg_ u) hash pm cyc u (pol_ u) encode q strategy

abbrev Test (L N D k : ℕ) (T Raw : Type) :=
  Config L N D → BLSScalar → Scored L N D k T Raw → Prop

noncomputable def score (test : Test L N D k T Raw) :=
  Pr{let z ← sampled R hash pm encode q Client}[test (reg_ z.1) z.1 z.2]

local notation "Cost" => score R hash pm w cap encode P q
local notation "Whole" => (fun c x => ProviderWin c hash pm x encode)

theorem score_law (test : Test L N D k T Raw) :
    Cost test = Avg (fun u => Pr{let z ← TrialAt u}[test (reg_ u) u z]) := by
  let : MeasurableSpace BLSScalarˣ := ⊤
  unfold score sampled Trial.average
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

local notation "BaseRisk" => bundled R hash pm w cap encode P q
local notation "Separated" => separateScores R hash pm w cap encode P q
local notation "Prev_" u:arg => before (reg_ u) hash pm cyc u (pol_ u) (act_ u)
local notation "Prior" => Avg (fun u => Prev_ u)
local notation "At_" u:arg => Mixed.Group.Eager.bound (reg_ u) hash pm cyc u (pol_ u) (act_ u) encode P q

noncomputable def contact := Prior

noncomputable def exposureLimit :=
  ((cap.shows * (cap.reads + 4*cap.checks) + 4 * cap.shows.choose 2 : ℕ) : ℝ≥0∞) / blsOrder

noncomputable def fixed (Nonce : Type) [Fintype Nonce] :=
  (((cap.reads + 4*cap.checks) + 4 * cap.shows : ℕ) : ℝ≥0∞) / Fintype.card Nonce +
    ((q+8) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord

noncomputable def budget (Nonce : Type) [Fintype Nonce] (term : ℝ≥0∞) :=
  fixed cap q Nonce + (term + ((cap.corruptions : ℝ≥0∞) / blsOrder + contact R hash pm w cap))

section
variable [Fintype T]
theorem average_bound :
    Avg (fun u => At_ u) ≤ budget R hash pm w cap q T BaseRisk := by
  let C := (cap.corruptions : ℝ≥0∞) / blsOrder
  let G := fun u : BLSScalarˣ => risk (reg_ u) hash pm cyc u (pol_ u) (act_ u) encode P q
  have E : ∀ u : BLSScalarˣ, At_ u = fixed cap q T + (G u + (C + Prev_ u)) := by
    intro u
    unfold Mixed.Group.Eager.bound fee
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

end

noncomputable def keptAt (u : BLSScalarˣ) :=
  Mixed.Group.Eager.retained (reg_ u) hash pm cyc u (pol_ u) (act_ u) encode P q
noncomputable def sentAt (u : BLSScalarˣ) :=
  Mixed.Group.Eager.original (reg_ u) hash pm cyc u (pol_ u) (act_ u) encode P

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
  (∀ c, Code.budget (Client c).service (cap.issues + cap.corruptions) cap.checks) ∧
  contact R hash pm w cap ≤ exposureLimit cap ∧
  expRuns K ≤ (q : ℝ≥0∞) + 9 ∧
  ∀ (u : BLSScalarˣ) st t j, expRuns (Blocks.attempts (setting (reg_ u) (encode j) hash pm)
    slots (key (reg_ u) (encode j) hash pm) t (P (reg_ u) st j) q) ≤ (q : ℝ≥0∞) + 9

local notation "Result" => Guarantees R hash pm w cap encode P q

private theorem combine (seeds : validSeeds R pm) (inj : Function.Injective encode)
    (limit : limited R P q) (term : ℝ≥0∞) (pay : Avg (fun u => At_ u) ≤ Pay term) :
    Result term := by
  have H := fun u : BLSScalarˣ => Mixed.Group.Eager.afterInterleaved (reg_ u) hash pm cyc u
    (pol_ u) (act_ u) encode P q (R.setup u) (seeds u) inj (limit u)
  refine ⟨IssuerDraw.original drawₓ Runs Sent (fun _ z => (z.1,z.2.1,z.2.2.1))
      (fun u => (H u).1),?_,?_,?_,?_,calls R pm w cap P,?_,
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

end DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn
