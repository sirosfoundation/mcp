-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Verify.Sampled

/-! One sampled-key bound on the six-field overlapping installation.
The program fixes all public choices before sampling the issuer. The
verifier and display use the registration-specific digest and scope. -/
namespace DeviceBinding.DateComparison.Six.Sharp.Group.Eager
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online SharpVec.WithPm
open Socket.Credential OracleComp OracleSpec ENNReal SharpVec.WithPm.Mixed
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn
variable (p : Parameters)
variable [DecidableEq (SharpVec.Address 6 2 1)] {n users : ℕ} {S : Type}
    (w : Config 6 2 1 → (Fin n → Fin users) × List (Mixed.Group.Eager.Move 6 2 1 2 n users BLSScalar S) × S) (cap : Limits)
    (P : Config 6 2 1 → S → Challenge →
      OracleComp (ProverSpec (Hash 6 2 1) FieldWord) (Submission 6 2 1 2))
    (q : ℕ)
local notation "Reg" => registration p
local notation "F" => DatePm.Example.pmPort p
local notation "H" => withFamily p
local notation "Client" => program Reg F w cap P
local notation "Bound" => Guarantees Reg H F w cap packed P q

noncomputable def fromPublic (a : Mixed.Group.Eager.Agenda 6 2 1 2 n users BLSScalar S)
    (P : Config 6 2 1 → S → Challenge →
      OracleComp (ProverSpec (Hash 6 2 1) FieldWord) (Submission 6 2 1 2))
    (params : Config 6 2 1) (pm : PolynomialPseudonymPortConfig 2 2) :=
  Mixed.Group.Eager.publicPlan params pm policy a P

noncomputable def sampleReporter (r : Registration 6 2 1 BLSScalar)
    (pm : PolynomialPseudonymPortConfig 2 2) (c : Config 6 2 1) :=
  let v := r.forIssuer c.issuer
  fromPublic (schedule w cap v) P v pm

local notation "Client₆" => sampleReporter w cap P Reg F

theorem same_reporter : Client₆ = Client := rfl

theorem same_sampled : sampled Reg H F packed q Client₆ = sampled Reg H F packed q Client :=
  congrArg (sampled Reg H F packed q) (same_reporter p w cap P)

def SixBudget (term : ℝ≥0∞) :=
  Bound term ∧ Client₆ = Client ∧
  ∀ c, Mixed.Group.Eager.Code.budget (Client₆ c).service (cap.issues + cap.corruptions) cap.checks

theorem afterInterleavedSixSampled
    (limit : ∀ (u : BLSScalarˣ) st j,
      IsQueryBoundP (P (install p u) st j) (· matches .inr _) q) :
    SixBudget p w cap P q (bundled Reg H F w cap packed P q) :=
  ⟨afterInterleavedSampled Reg H F w cap packed P q (seeds p)
    (fun _ _ h => packed_injective (congrArg Subtype.val h))
    (fun u st j => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (limit u st j)),
    same_reporter p w cap P, Mixed.Group.Eager.Drawn.calls Reg F w cap P⟩

theorem afterInterleavedSixSampledSplit
    (limit : ∀ (u : BLSScalarˣ) st j,
      IsQueryBoundP (P (install p u) st j) (· matches .inr _) q) :
    SixBudget p w cap P q (separateScores Reg H F w cap packed P q) :=
  ⟨afterInterleavedSampledSplit Reg H F w cap packed P q (seeds p)
    (fun _ _ h => packed_injective (congrArg Subtype.val h))
    (fun u st j => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (limit u st j)),
    same_reporter p w cap P, Mixed.Group.Eager.Drawn.calls Reg F w cap P⟩

end DeviceBinding.DateComparison.Six.Sharp.Group.Eager
