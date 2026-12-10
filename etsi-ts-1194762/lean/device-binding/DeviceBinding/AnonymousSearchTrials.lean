-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPass
import DeviceBinding.AuxiliaryReplayTrials

/-! All replacements of the retained original run under the same evolving
memo. Later trials still make their physical calls after a passing trial. -/
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd
open SharedShaReplay.AuxiliaryTrials Signing.ReplayAuxiliary
variable {honest : Nat} {A : Type}

def collectTrials (P : OracleComp (WalletClient honest) A) (k : BindingDigest) :
    (n : Nat) → (Fin n → Prefix128) → IndexedMemo honest →
      OracleComp (WalletClient honest) (Fin n → A)
  | 0, _, _ => pure Fin.elim0
  | n+1, words, memo => do
    let ((a,_), next) ← indexedTapePass
      (simulateQ (shakeStep (ShakeProjection.address k) (words 0)) P) memo
    let tail ← collectTrials P k n (fun i => words i.succ) next
    pure (Fin.cons a tail)

def completeTrials (P : OracleComp (WalletClient honest) A) (accepted : A → Bool)
    (root : A → BindingDigest) (k : BindingDigest) (original : Prefix128) {T : Nat}
    (words : Fin T → Prefix128) (memo : IndexedMemo honest) :
    OracleComp (WalletClient honest) (Option (Prefix128 × A)) :=
  (fun rows =>
    let check := fun i => decide (words i ≠ original) && accepted (rows i) && decide (root (rows i) = k)
    (firstPassing check id).map fun i => (words i, rows i)) <$> collectTrials P k T words memo

theorem completeTrials_returned (P : OracleComp (WalletClient honest) A) (accepted : A → Bool)
    (root : A → BindingDigest) (k : BindingDigest) (original : Prefix128) {T : Nat}
    (words : Fin T → Prefix128) (memo : IndexedMemo honest) (w : Prefix128) (a : A)
    (found : some (w,a) ∈ support (completeTrials P accepted root k original words memo)) :
    w ∈ List.ofFn words ∧ w ≠ original ∧ accepted a = true ∧ root a = k := by
  rw [completeTrials, support_map] at found
  obtain ⟨rows, _, got⟩ := found
  obtain ⟨i, hit, eq⟩ := Option.map_eq_some_iff.mp got
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have checked := firstPassing_sound _ id i hit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
  exact ⟨List.mem_ofFn.mpr ⟨i,rfl⟩, checked.1.1, checked.1.2, checked.2⟩

private theorem patched_budget (P : OracleComp (WalletClient honest) A) (q : Nat)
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

theorem completeTrials_signBudget (P : OracleComp (WalletClient honest) A) (accepted : A → Bool)
    (root : A → BindingDigest) (k : BindingDigest) (original : Prefix128) {T : Nat}
    (words : Fin T → Prefix128) (memo : IndexedMemo honest) (s : Nat)
    (budget : IsQueryBoundP P (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (completeTrials P accepted root k original words memo)
      (fun q => baseCost Sum.isRight q = true) (T*s) := by
  rw [completeTrials, isQueryBoundP_map_iff]
  induction T generalizing memo with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n*s) s]
    apply isQueryBoundP_bind (indexedTapePass_signBudget _ _ s (patched_budget P s _ _ budget))
    rintro ⟨⟨a,log⟩,next⟩ _
    dsimp only
    rw [bind_pure_comp, isQueryBoundP_map_iff]
    exact ih _ next

end DeviceBinding.AnonymousEnrollment.Search
