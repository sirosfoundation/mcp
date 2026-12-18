-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpSetupLaw

/-! Conditional recovery when both the public generators and the
issuer key are sampled. Every advantage refers to the same setup law.
The indexed family may restrict to approved installations. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

namespace Sample.Setup
open Honest.Online OracleComp OracleSpec ENNReal

variable {I Msg St N : Type} (draw : ProbComp I) (reg : I → Registration Msg)

variable (V : Strategy Msg St N) [DecidableEq Address] [SampleableType N]
    (q₂ : ℕ) (limit : Option ℕ)
local notation "T" => trial draw reg V q₂ limit
local notation "A" => reporterAt V q₂ limit
local notation "O" => reference draw reg V

variable [Fintype N] (q₁ s : ℕ)

noncomputable def allowance : ℝ≥0∞ :=
  fee (Fintype.card N) q₁ q₂ limit + charge draw reg A

local notation "B" => allowance draw reg V q₂ limit q₁

theorem bad_event (h : ∀ i, Budgets (reg i) V q₁ q₂ s) :
    Pr{let z ← T}[FrameMiss z.1 V z.2] ≤ B := by
  have hist := ledger draw reg V q₂ limit q₁ s h
  have ex : Pr{let z ← T}[won z.1 (send z.1 V z.2)] = charge draw reg A := by
    exact (by rw [← scores,submitted,prEvent_map])
  rw [allowance,← ex]
  refine le_trans (prEvent_mono_of_support _ _ _ ?_)
    ((prEvent_or_le _ _ _).trans
      (add_le_add (replay_error draw reg V q₂ limit q₁ s h) le_rfl))
  intro z hz miss
  exact disjunction z.1 V z.2 (hist z hz) ((same_miss z.1 V z.2).mp miss)

theorem no_record (h : ∀ i, Budgets (reg i) V q₁ q₂ s) :
    Pr{let z ← O}[NoRow z.1 V z.2] ≤ B := by
  have e := retained draw reg V q₂ limit q₁ s h
  rw [← e.prEvent_eq,prEvent_map]
  refine le_trans (prEvent_mono _ _ _ ?_) (bad_event draw reg V q₂ limit q₁ s h)
  intro z hz
  exact (same_miss z.1 V z.2).mpr (forget_miss z.1 V z.2 hz)

/-- Uniform programs across all installed registrations. The signature
query charge also applies if the report is further projected. -/
theorem recovery (h : ∀ i, Budgets (reg i) V q₁ q₂ s) :
    ((fun z => (z.1,forget z.2)) <$> T =ᵈ O) ∧
    (∀ z ∈ support (T), History z.1 V s z.2) ∧
    Pr{let z ← T}[FrameMiss z.1 V z.2] ≤ B ∧
    Pr{let z ← O}[NoRow z.1 V z.2] ≤ B ∧
    Runs q₂ limit (Prod.snd <$> T) ∧
    (∀ i p, (reg i).Installed p → ∀ {U : Type} (f : Option Report → U),
      IsQueryBoundP (projectClient A f p) (fun u => u.isRight = true) s) := by
  exact ⟨retained draw reg V q₂ limit q₁ s h,ledger draw reg V q₂ limit q₁ s h,
    bad_event draw reg V q₂ limit q₁ s h,no_record draw reg V q₂ limit q₁ s h,
    executions draw reg V q₂ limit q₁ s h,fun i p hp {_} f =>
      project_calls p A f s (calls (reg i) V q₂ limit q₁ s (h i) p hp)⟩

/-- A provider interpreting authentication as freshness of the
combined point must account for the remaining collision term. -/
theorem split :
    B = fee (Fintype.card N) q₁ q₂ limit + (keyAdv draw reg A + (zeroAdv draw reg A +
      (relationAdv draw reg A + (pointAdv draw reg A + collisionAdv draw reg A)))) := by
  rw [allowance,charge,pair_score]

end Sample.Setup
end DeviceBinding.SharpDate.Keyed
