-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpSetupGames

/-! The public strategy is chosen before both setup draws. The joint
laws retain the selected registration, issuer, successful pre-nonce
records, nonce and original packet with its three verifier answers. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Sample.Setup
open Honest.Online OracleComp OracleSpec ENNReal

variable {I Msg St N : Type} (draw : ProbComp I) (reg : I → Registration Msg)

variable (V : Strategy Msg St N) [DecidableEq Address] [SampleableType N]
    (q₂ : ℕ) (limit : Option ℕ)

noncomputable def trial : ProbComp (Registration Msg × Trial Msg N) :=
  joint draw reg fun R => play R V q₂ limit

noncomputable def reference : ProbComp (Registration Msg × View Msg N) :=
  joint draw reg fun R => original R V

local notation "T" => trial draw reg V q₂ limit
local notation "A" => reporterAt V q₂ limit
local notation "O" => reference draw reg V

theorem submitted :
    game draw reg A = (fun z => (z.1,send z.1 V z.2)) <$> T := by
  rw [game,joint,trial,joint,map_bind]
  refine bind_congr fun i => ?_
  rw [send_law,Functor.map_map,Functor.map_map]

variable [Fintype N] (q₁ s : ℕ) (h : ∀ i, Budgets (reg i) V q₁ q₂ s)
include h

theorem retained :
    (fun z => (z.1,forget z.2)) <$> T =ᵈ O := by
  rw [trial,joint,map_bind,reference,joint]
  apply EvalDistEq.bind_right
  intro i
  have E := (original_law (reg i) V q₂ limit q₁ s (h i)).map (Prod.mk (reg i))
  rw [Functor.map_map] at E ⊢
  exact E

theorem ledger :
    ∀ z ∈ support (T), History z.1 V s z.2 := by
  intro z hz
  rw [trial,joint,mem_support_bind_iff] at hz
  obtain ⟨i,_,hz⟩ := hz
  rw [support_map] at hz
  obtain ⟨r,hr,rfl⟩ := hz
  exact logged (reg i) V q₂ limit q₁ s (h i) r hr

theorem replay_error :
    Pr{let z ← T}[NoPairs z.1 V z.2] ≤ fee (Fintype.card N) q₁ q₂ limit := by
  rw [trial,joint]
  refine prEvent_bind_le_of_forall_le _ _ _ fun i => ?_
  rw [prEvent_map]
  exact noPairs_bound (reg i) V q₂ limit q₁ s (h i)

open Rewinding MeasureTheory

theorem executions : Runs q₂ limit (Prod.snd <$> T) := by
  have E : Prod.snd <$> T = draw >>= fun i => play (reg i) V q₂ limit := by
    rw [trial,joint,map_bind]
    refine bind_congr fun i => ?_
    rw [Functor.map_map]
    exact id_map _
  rw [E]
  cases limit with
  | none =>
    let : MeasurableSpace I := ⊤
    change expRuns (draw >>= fun i => play (reg i) V q₂ none) ≤ (q₂ : ℝ≥0∞) + 7
    rw [expRuns_eq_expectedCalls,expectedCalls_bind]
    refine (lintegral_mono (g := fun _ => (q₂ : ℝ≥0∞) + 7) ?_).trans (by simp)
    intro i
    change expectedCalls (play (reg i) V q₂ none) ≤ (q₂ : ℝ≥0∞) + 7
    rw [← expRuns_eq_expectedCalls]
    exact runs (reg i) V q₂ none q₁ s (h i)
  | some t =>
    intro r hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨i,_,hr⟩ := hr
    exact runs (reg i) V q₂ (some t) q₁ s (h i) r hr

end Sample.Setup
end DeviceBinding.SharpDate.Keyed
