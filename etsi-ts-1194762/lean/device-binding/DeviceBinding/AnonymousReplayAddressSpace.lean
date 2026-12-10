-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousBbsByteAlias

/-! # A single physical SHA table for an original and its replay replacements

Address framing belongs to the reduction. The original verifier and wallet
continue to see their registered byte strings. Trial zero names the original
table, and a positive trial number names fresh cells in the challenger's
ordinary public SHA table. The construction allows arbitrary byte queries.
-/
namespace DeviceBinding.AnonymousEnrollment
open SharedShaXmd SharedShaReplay SharedShaReplay.AuxiliaryXmd SharedShaReplay.AuxiliaryCommon

private def frameWords : Nat → List UInt8 → List UInt8
  | 0, bytes => 0 :: bytes
  | t+1, bytes => 1 :: frameWords t bytes

private theorem frameWords_eq_iff (i j : Nat) (x y : List UInt8) :
    frameWords i x = frameWords j y ↔ i = j ∧ x = y := by
  induction i generalizing j with
  | zero => cases j <;> simp [frameWords]
  | succ i ih => cases j <;> simp [frameWords, ih]

def replayAddress (trial : Nat) (msg : ByteArray) : ByteArray :=
  ⟨(frameWords trial msg.data.toList).toArray⟩

theorem replayAddress_eq_iff (i j : Nat) (x y : ByteArray) :
    replayAddress i x = replayAddress j y ↔ i = j ∧ x = y := by
  constructor
  · intro eq
    have h := congrArg (fun b : ByteArray => b.data.toList) eq
    simp only [replayAddress, List.toList_toArray, frameWords_eq_iff] at h
    obtain ⟨rfl, same⟩ := h
    exact ⟨rfl, by cases x; cases y; simpa using congrArg List.toArray same⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Only the selected cell reads the fresh trial namespace. Every other byte
query, including an adversarial one, retains its original SHA answer. -/
def routedReplayAddress (trial : Nat) (selected query : ByteArray) : ByteArray :=
  if query = selected then replayAddress (trial+1) query else replayAddress 0 query

theorem routedReplayAddress_target_iff (trial : Nat) {selected target : ByteArray}
    (separate : selected ≠ target) (query : ByteArray) :
    routedReplayAddress trial selected query = replayAddress 0 target ↔ query = target := by
  by_cases eq : query = selected <;> simp [routedReplayAddress, eq, replayAddress_eq_iff, separate]

theorem routedReplayAddress_hash (physical : ByteArray → BindingDigest) (trial : Nat) (selected query : ByteArray) :
    physical (routedReplayAddress trial selected query) =
      Function.update (fun u => physical (replayAddress 0 u)) selected
        (physical (replayAddress (trial+1) selected)) query := by
  by_cases eq : query = selected
  · subst query
    simp [routedReplayAddress, Function.update_self]
  · rw [Function.update_of_ne eq]
    simp [routedReplayAddress, eq]

end DeviceBinding.AnonymousEnrollment
