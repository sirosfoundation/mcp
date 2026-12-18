-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpSampleClients

/-! Actual recovery under a sampled issuer. A single strategy fixes how
to process any public registration. The challenger samples a nonzero key,
installs its public point, runs the client's pre-nonce interaction once
and scores the retained result at that same key. -/

namespace DeviceBinding.SharpDate.Keyed.Sample
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest.Online OracleComp OracleSpec ENNReal

variable {Msg St N : Type}

variable (R : Registration Msg) (V : Strategy Msg St N)
    [DecidableEq Address] [SampleableType N] (q₂ : ℕ) (limit : Option ℕ)

local notation "T" => play R V q₂ limit
local notation "A" => reporterAt V q₂ limit

omit [SampleableType N] in
theorem disjunction (r : Trial Msg N) {s : ℕ} (hist : History R V s r)
    (miss : Miss R V r) :
    NoPairs R V r ∨ won R (send R V r) := by
  let k := r.1.1
  let p := R.parameters k
  let d := V.request p
  let n := V.nonce p r.1.2.2.1
  have nz : p.pg.Y1 ≠ 0 := by
    change R.pg.Y1 ≠ 0
    intro zero
    exact one_ne_zero (R.cyclic.injective (a₁ := 1) (a₂ := 0) (by simp [zero]))
  obtain ⟨ok,bad⟩ := miss
  by_cases found : Replay.Found p d n V.hash r.1.2.2.2.1 r.1.2.2.2.2
  · exact .inr ((classify p d n V.hash k (R.policy p) r.1.2.1 nz hist.1
      r.1.2.2.2 ok found).resolve_left bad)
  · exact .inl ⟨ok,found⟩

omit [DecidableEq Address] [SampleableType N] in
theorem forget_miss (r : Trial Msg N) (bad : NoRow R V (forget r)) : Miss R V r := by
  let k := r.1.1
  let p := R.parameters k
  exact ⟨bad.1,fun v => bad.2 (supports p (V.request p) (V.nonce p r.1.2.2.1)
    V.hash k (R.policy p) r.1.2.1 r.1.2.2.2 v)⟩

variable [Fintype N]

noncomputable def budget (q₁ : ℕ) : ℝ≥0∞ :=
  fee (Fintype.card N) q₁ q₂ limit +
    (keyScore R A + (zeroScore R A + (relationScore R A + authScore R A)))

/-- Same-run attribution, including errors on accepted packets for which
another witness may exist. For a finite limit use the stopped clients and
one tail. A fixed strategy need only respect the budgets on installations
covered by the key sampler. -/
theorem recovery (q₁ s : ℕ) (h : Budgets R V q₁ q₂ s) :
    (forget <$> T =ᵈ original R V) ∧
    (∀ r ∈ support T, History R V s r) ∧
    Pr{let r ← T}[Miss R V r] ≤ budget R V q₂ limit q₁ ∧
    Pr{let z ← original R V}[NoRow R V z] ≤ budget R V q₂ limit q₁ ∧
    Runs q₂ limit (T) ∧
    (∀ p, R.Installed p → ∀ {U : Type} (f : Option Report → U),
      IsQueryBoundP (projectClient A f p) (fun u => u.isRight = true) s) := by
  have originalEq := original_law R V q₂ limit q₁ s h
  have hist := logged R V q₂ limit q₁ s h
  have fail : Pr{let r ← T}[Miss R V r] ≤ budget R V q₂ limit q₁ := by
    rw [budget,← combined_eq,combinedAdv,send_law,prEvent_map]
    refine le_trans (prEvent_mono_of_support _ _ _ ?_)
      ((prEvent_or_le _ _ _).trans (add_le_add (noPairs_bound R V q₂ limit q₁ s h) le_rfl))
    exact fun r hr => disjunction R V r (hist r hr)
  refine ⟨originalEq,hist,fail,?_,runs R V q₂ limit q₁ s h,
    fun p hp {_} f => project_calls p A f s (calls R V q₂ limit q₁ s h p hp)⟩
  rw [← originalEq.prEvent_eq,prEvent_map]
  exact (prEvent_mono _ _ _ (forget_miss R V)).trans fail

end DeviceBinding.SharpDate.Keyed.Sample
