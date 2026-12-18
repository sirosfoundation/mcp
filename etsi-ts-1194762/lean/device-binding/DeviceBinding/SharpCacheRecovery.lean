-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCacheJoint
import DeviceBinding.SharpSetupRecovery

/-! The accepted contact term is measured on the scored original,
with the earlier cache. The existing public reduction clients and
their four winning conditions remain unchanged. -/

namespace DeviceBinding.SharpDate.Keyed.Sample.Recorded
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online
open ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw St N I : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (V : Strategy Raw St N) [DecidableEq Address] [SampleableType N]
    (q₂ : ℕ) (limit : Option ℕ)
local notation "T" => Setup.trial draw reg V q₂ limit
local notation "O" => Setup.reference draw reg V

local notation "F" => trials draw reg V q₂ limit
local notation "P" => reference draw reg V
local notation "C" => hits draw reg V
local notation "A" => reporterAt V q₂ limit

variable [Fintype N] (q₁ s : ℕ) (budget : ∀ u, Budgets (reg u) V q₁ q₂ s)

noncomputable def allowance := C + penalty q₂ limit + Setup.charge draw reg A

local notation "B" => allowance draw reg V q₂ limit
include budget

theorem bad_event : Pr{let z ← T}[FrameMiss z.1 V z.2] ≤ B := by
  have hist := Setup.ledger draw reg V q₂ limit q₁ s budget
  have ex : Pr{let z ← T}[won z.1 (send z.1 V z.2)] = Setup.charge draw reg A := by
    rw [← Setup.scores,Setup.submitted,prEvent_map]
  rw [allowance,← ex]
  refine le_trans (prEvent_mono_of_support _ _ _ ?_)
    ((prEvent_or_le _ _ _).trans
      (add_le_add (no_pairs draw reg V q₂ limit (fun u => (budget u).phase)) le_rfl))
  intro z hz miss
  exact disjunction z.1 V z.2 (hist z hz) ((same_miss z.1 V z.2).mp miss)

theorem no_record : Pr{let z ← O}[NoRow z.1 V z.2] ≤ B := by
  have e := Setup.retained draw reg V q₂ limit q₁ s budget
  rw [← e.prEvent_eq,prEvent_map]
  refine le_trans (prEvent_mono _ _ _ ?_) (bad_event draw reg V q₂ limit q₁ s budget)
  intro z hz
  exact (same_miss z.1 V z.2).mpr (forget_miss z.1 V z.2 hz)

theorem recovery :
    ((fun z => (z.1,z.2.1,forget z.2.2)) <$> F =ᵈ P) ∧
    ((fun z => (z.1,z.2.2)) <$> F =ᵈ T) ∧
    ((fun z => (z.1,z.2.2)) <$> P =ᵈ O) ∧
    (∀ z ∈ support T, History z.1 V s z.2) ∧
    Pr{let z ← T}[FrameMiss z.1 V z.2] ≤ B ∧
    Pr{let z ← O}[NoRow z.1 V z.2] ≤ B ∧
    Runs q₂ limit (Prod.snd <$> T) ∧
    (∀ u p, (reg u).Installed p → ∀ {U : Type} (f : Option Report → U),
      IsQueryBoundP (projectClient A f p) (fun u => u.isRight = true) s) :=
  ⟨joint draw reg V q₂ limit (fun u => (budget u).phase),trial_law draw reg V q₂ limit,
    reference_law draw reg V,Setup.ledger draw reg V q₂ limit q₁ s budget,
    bad_event draw reg V q₂ limit q₁ s budget,no_record draw reg V q₂ limit q₁ s budget,
    Setup.executions draw reg V q₂ limit q₁ s budget,fun u p hp {_} f =>
      project_calls p A f s (calls (reg u) V q₂ limit q₁ s (budget u) p hp)⟩

omit budget in
theorem allowance_le (m : ℕ) (sm : ∀ u, Price (reg u) V m) :
    B ≤ Setup.allowance draw reg V q₂ limit m := by
  cases limit <;>
    simp only [allowance,Setup.allowance,penalty,fee,add_assoc] <;>
    exact add_le_add (count draw reg V m sm) le_rfl

end DeviceBinding.SharpDate.Keyed.Sample.Recorded
