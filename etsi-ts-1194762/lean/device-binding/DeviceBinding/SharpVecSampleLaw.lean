-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecSample

namespace DeviceBinding.SharpVec.Keyed.Sample
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Honest.Online OracleComp OracleSpec ENNReal
open MeasureTheory Rewinding
variable {L N D : ℕ} {Msg St Nonce : Type}
variable (R : Registration L N D Msg) (V : Strategy L N D Msg St Nonce)
    [DecidableEq (Address L N D)] [SampleableType Nonce] (q₂ : ℕ) (limit : Option ℕ)
local notation "T" => play R V q₂ limit

def NoPairs (r : Trial L N D Msg Nonce) : Prop :=
  let p := R.parameters r.1.1
  missing p V.hash r.1.1 (V.nonce p) (remove r)

variable [Fintype Nonce]
variable (q₁ s : ℕ) (h : Budgets R V q₁ q₂ s)
include h

theorem original_law : forget <$> T =ᵈ original R V := by
  rw [play,map_bind,original]
  apply EvalDistEq.bind_right
  intro k
  have law := ((point R V q₂ limit k q₁ s h).1).map (Prod.mk k)
  rw [Functor.map_map] at law ⊢
  exact law

theorem logged : ∀ r ∈ support T, History R V s r := by
  intro r hr
  rw [play,mem_support_bind_iff] at hr
  obtain ⟨k,_,hr⟩ := hr
  rw [support_map] at hr
  obtain ⟨y,hy,rfl⟩ := hr
  exact (point R V q₂ limit k q₁ s h).2.1 y hy


theorem missing_bound :
    Pr{let r ← T}[NoPairs R V r] ≤ Replay.price Nonce q₁ q₂ limit := by
  rw [play]
  refine prEvent_bind_le_of_forall_le _ _ _ fun k => ?_
  rw [prEvent_map]
  let cfg := R.parameters k
  have hp := R.installed k
  exact (Replay.online_replay cfg V.hash k (R.policy cfg) V.client (V.nonce cfg) V.prover
    q₂ limit (h.injective _ hp) q₁ (h.prior _ hp) (h.phase _ hp) s (h.signs _ hp)).2.2.1

theorem runs : Replay.Costs q₁ q₂ limit (T) := by
  cases limit with
  | none =>
    have bound : expRuns (play R V q₂ none) ≤ (q₂ : ℝ≥0∞) + 7 := by
      let : MeasurableSpace Issuer := ⊤
      rw [expRuns_eq_expectedCalls,play,expectedCalls_bind]
      calc
        _ ≤ ∫⁻ _, ((q₂ : ℝ≥0∞) + 7) ∂𝒟[keys] := by
          apply lintegral_mono
          intro k
          change expectedCalls ((fun z : Run L N D Msg Nonce => ((k,z.1),z.2)) <$> run R V q₂ none k) ≤ _
          rw [expectedCalls_map_output (Prod.mk k),← expRuns_eq_expectedCalls]
          exact (point R V q₂ none k q₁ s h).2.2.2.1
        _ ≤ _ := by
          rw [lintegral_const]
          exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one keys)
    refine ⟨bound,?_⟩
    rw [SharpDate.Replay.exp_allowance]
    exact add_le_add le_rfl (mul_le_mul' le_rfl bound)
  | some t =>
    intro r hr
    rw [play,mem_support_bind_iff] at hr
    obtain ⟨k,_,hr⟩ := hr
    rw [support_map] at hr
    obtain ⟨y,hy,rfl⟩ := hr
    exact (point R V q₂ (some t) k q₁ s h).2.2.2 y hy

end DeviceBinding.SharpVec.Keyed.Sample
