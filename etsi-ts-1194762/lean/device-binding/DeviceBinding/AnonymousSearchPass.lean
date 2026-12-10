-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousReplayPass

/-! Indexed SHAKE retries retain one original and thread the private tape and
addressed signing memo through all trials. Public SHA and signing stay open. -/

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon

variable {honest : Nat} {A : Type}

def shakeStep (address : ByteArray) (word : Prefix128) :
    QueryImpl (WalletClient honest) (OracleComp (WalletClient honest))
  | .inl p => (WalletClient honest).query (.inl p)
  | .inr (.inl t) => (WalletClient honest).query (.inr (.inl t))
  | .inr (.inr k) => if k = address then pure word else (WalletClient honest).query (.inr (.inr k))

def retries (P : OracleComp (WalletClient honest) A) (accepted : A → Bool)
    (root : A → BindingDigest) (originalRoot : BindingDigest) (originalWord : Prefix128) :
    List Prefix128 → IndexedMemo honest → OracleComp (WalletClient honest) (Option (Prefix128 × A))
  | [], _ => pure none
  | w :: ws, memo => do
    if w = originalWord then retries P accepted root originalRoot originalWord ws memo
    else
      let ((a, _), next) ← indexedTapePass
        (simulateQ (shakeStep (ShakeProjection.address originalRoot) w) P) memo
      if accepted a && decide (root a = originalRoot) then pure (some (w, a))
      else retries P accepted root originalRoot originalWord ws next

/-- All candidates replay the same wallet and reader at the original's root.
The caller supplies the raw addresses in the earlier SHAKE query history.
A pinned address is never overridden. -/
def indexedSearch (P : OracleComp (WalletClient honest) A) (accepted : A → Bool)
    (root : A → BindingDigest) (pinned : ByteArray → Bool) (words : List Prefix128) :
    OracleComp (WalletClient honest) (A × Option (Prefix128 × A)) := do
  let ((a,_), memo) ← indexedTapePass P (Rewinding.fixedTape.empty, fun _ => none)
  let k := root a
  let addr := ShakeProjection.address k
  if accepted a && !pinned addr then
    let originalWord ← (WalletClient honest).query (.inr (.inr addr))
    Prod.mk a <$> retries P accepted root k originalWord words memo
  else pure (a, none)

private theorem modified_signBudget (P : OracleComp (WalletClient honest) A) (q : Nat)
    (addr : ByteArray) (word : Prefix128)
    (budget : IsQueryBoundP P (fun t => baseCost Sum.isRight t = true) q) :
    IsQueryBoundP (simulateQ (shakeStep addr word) P) (fun t => baseCost Sum.isRight t = true) q := by
  apply budget.simulateQ_of_step
  · intro t ht
    rcases t with (n | req) | aux <;> simp [baseCost] at ht
    exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · intro t ht
    rcases t with p | (other | k)
    · exact (isQueryBoundP_query_iff _ _ 0).2 (fun h => (ht h).elim)
    · exact (isQueryBoundP_query_iff _ _ 0).2 (fun h => (ht h).elim)
    · simp only [shakeStep]
      split
      · exact isQueryBoundP_pure _ _ _
      · exact (isQueryBoundP_query_iff _ _ 0).2 (fun h => (ht h).elim)

theorem retries_signBudget (P : OracleComp (WalletClient honest) A) (accepted : A → Bool)
    (root : A → BindingDigest) (k : BindingDigest) (originalWord : Prefix128)
    (words : List Prefix128) (memo : IndexedMemo honest) (q : Nat)
    (budget : IsQueryBoundP P (fun t => baseCost Sum.isRight t = true) q) :
    IsQueryBoundP (retries P accepted root k originalWord words memo)
      (fun t => baseCost Sum.isRight t = true) (words.length * q) := by
  induction words generalizing memo with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons w ws ih =>
    simp only [retries, List.length_cons, Nat.succ_mul, Nat.add_comm (ws.length * q) q]
    split
    · exact (ih memo).mono (by omega)
    · apply isQueryBoundP_bind (indexedTapePass_signBudget _ _ q (modified_signBudget P q _ w budget))
      rintro ⟨⟨a,log⟩,next⟩ _
      split
      · exact isQueryBoundP_pure _ _ _
      · exact ih next

/-- Worst-case physical calls, summed over handles and counting refusals.
An unchanged replacement word or a successful early trial can save passes. -/
theorem indexedSearch_signBudget (P : OracleComp (WalletClient honest) A) (accepted : A → Bool)
    (root : A → BindingDigest) (pinned : ByteArray → Bool) (words : List Prefix128) (q : Nat)
    (budget : IsQueryBoundP P (fun t => baseCost Sum.isRight t = true) q) :
    IsQueryBoundP (indexedSearch P accepted root pinned words)
      (fun t => baseCost Sum.isRight t = true) ((1 + words.length) * q) := by
  rw [Nat.add_mul, Nat.one_mul]
  apply isQueryBoundP_bind (indexedTapePass_signBudget P _ q budget)
  rintro ⟨⟨a,log⟩,memo⟩ _
  dsimp only
  split
  · rw [← Nat.zero_add (words.length * q)]
    apply isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp [baseCost]))
    intro word _
    rw [isQueryBoundP_map_iff]
    exact retries_signBudget P accepted root (root a) word words memo q budget
  · exact isQueryBoundP_pure _ _ _

end DeviceBinding.AnonymousEnrollment.Search
