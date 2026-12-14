-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1BbsMixedPrivacy
import DeviceBinding.G1ScalarContinuation

/-! # Registered BBS privacy with prior mixed-oracle queries -/

namespace DeviceBinding.AcceptedTranscript.G2.FourEntryHolderConfig

open BbsVectorPrivacy CanonicalFourSlot OracleComp OracleSpec ENNReal MeasureTheory Socket

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

variable {L N U k : Nat} {Tom : Type} {cfg : TransferConfig}
variable (h : FourEntryHolderConfig L N U k Tom cfg)

private theorem bbsAttempt_preserves (cache : h.Cache)
    {out : Option (BbsStageOutput L N) × h.Cache} (supported : out ∈ support (h.bbsAttempt.run cache)) :
    ∀ key reply, cache key = some reply → out.2 key = some reply := by
  rw [← support_eq_of_evalDistEq (h.bbsAttempt_uniformTape cache)] at supported
  obtain ⟨tape, _, reached⟩ := (mem_support_bind_iff _ _ _).mp supported
  unfold bbsAttemptWithTape at reached
  split at reached
  · simp only [bbsAttemptFromCoins, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at reached
    obtain ⟨entry, lookup, rfl⟩ := reached
    exact (scalarStep_support _ _ lookup).2
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    rw [reached]
    exact fun _ _ present => present

private theorem bbsRetries_preserve (retries : Nat) (cache : h.Cache)
    {out : Option (BbsStageOutput L N) × h.Cache}
    (supported : out ∈ support ((firstOrRetry h.bbsAttempt retries).run cache)) :
    ∀ key reply, cache key = some reply → out.2 key = some reply := by
  induction retries generalizing cache with
  | zero => exact h.bbsAttempt_preserves cache supported
  | succ n ih =>
    change out ∈ support (h.bbsAttempt.run cache >>= _) at supported
    obtain ⟨⟨_ | a, next⟩, first, rest⟩ := (mem_support_bind_iff _ _ _).mp supported
    · exact fun key reply present => ih next rest key reply (h.bbsAttempt_preserves cache first key reply present)
    · rw [support_pure, Set.mem_singleton_iff] at rest
      rw [rest]
      exact h.bbsAttempt_preserves cache first

/-- All occupied addresses retain their raw replies after the real wide
stage, including pre-query failures and response aborts on any retry. -/
theorem bbsWideStage_preserves (cache : h.Cache)
    {out : Option (BbsStageOutput L N) × h.Cache} (supported : out ∈ support (h.bbsWideStage.run cache)) :
    ∀ key reply, cache key = some reply → out.2 key = some reply := by
  classical
  have reached := h.bbsWideStage_support_subset cache supported
  by_cases commit : ∀ j, h.bbsStatement.commitments j ≠ 0
  · have stage : h.bbsStage = firstOrRetry h.bbsAttempt h.bbsRetries := ite_eq_left commit
    rw [stage] at reached
    exact h.bbsRetries_preserve h.bbsRetries cache reached
  · have stage : h.bbsStage = pure none := ite_eq_right commit
    rw [stage, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    rw [reached]
    exact fun _ _ present => present

end DeviceBinding.AcceptedTranscript.G2.FourEntryHolderConfig
