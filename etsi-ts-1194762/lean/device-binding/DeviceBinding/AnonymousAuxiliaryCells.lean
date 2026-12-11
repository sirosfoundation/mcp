-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousAuxiliaryWallet
import DeviceBinding.AnonymousDigestSigningResolved

/-! Exact semantics of every public request by the bounded native SHA replay. -/
namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.AuxiliaryTransfer

variable {limbs reps honest : Nat}

def originalRoles (H : ByteArray → BindingDigest) : World limbs reps := worldAtRoles H 0 (fun _ => false)
def originalBbsSeeds (H : ByteArray → BindingDigest) : SeedTable :=
  fun seed => H (replayAddress 0 (blockKey seed.val 1 bbsTag))

theorem originalCells (fits : limbs*reps ≤ 65536) (H : ByteArray → BindingDigest) :
    sha (bbsOutside (H ∘ replayAddress 0) (originalBbsSeeds H)) (originalRoles (limbs := limbs) (reps := reps) H) =
      H ∘ replayAddress 0 := by
  have seeds : bbsOutside (H ∘ replayAddress 0) (originalBbsSeeds H) = H ∘ replayAddress 0 := by
    funext msg
    unfold bbsOutside joinFirst
    split
    · rfl
    · rename_i seed h
      rw [(readFirst_spec bbsTag msg seed).mp h]
      rfl
  rw [seeds]
  funext msg
  rw [originalRoles,roleWorld_hash fits]
  cases h : readRole limbs reps msg <;> simp [routeRoles,h,tagRole]

/-- Every public selection is an exact deterministic function of the base
table; it does not depend on the signer's response table. -/
def routed (H : ByteArray → BindingDigest) (reps : Nat) (root : BindingDigest) (payload : ByteArray) :
    AuxiliaryJob limbs → ByteArray → ByteArray
  | .transfer j i => transferPoolRoute (reps := reps) i root j
  | .field r i => scalarPoolRoute 1 i (firstAddress (H ∘ replayAddress 0) (roleInput r root) (roleDST r))
  | .bbs i => scalarPoolRoute 2 i (firstAddress (H ∘ replayAddress 0) payload bbsTag)

theorem jobRoute_resolved (H : ByteArray → BindingDigest) (tab : Key honest → Reply) (reps : Nat)
    (root : BindingDigest) (payload : ByteArray) (j : AuxiliaryJob limbs) :
    simulateQ (resolved H tab) (jobRoute reps root payload j) = pure (routed H reps root payload j) := by
  cases j <;> rfl

/-- Analytic trial table for the exact publicly selected wallet job. All
tables have the same registered original and the same underlying physical SHA. -/
def jobTable (H : ByteArray → BindingDigest) (root : BindingDigest) (payload : ByteArray)
    (j : AuxiliaryJob limbs) : ByteArray → BindingDigest :=
  let base := H ∘ replayAddress 0
  let s := originalBbsSeeds H
  let w := originalRoles (limbs := limbs) (reps := reps) H
  let rem := bbsOutside base s
  match j with
  | .transfer j i => sha rem (transferWorld w root j (fun t => H (poolKey 0 i t.val)))
  | .field r i => sha rem (fieldWorld rem w root r (H (poolKey 1 i 0)))
  | .bbs i => sha (bbsOutside base (Function.update s (base (b0Key payload bbsTag)) (H (poolKey 2 i 0)))) w

theorem jobTable_exact (fits : limbs*reps ≤ 65536) (H : ByteArray → BindingDigest)
    (root : BindingDigest) (payload : ByteArray) (j : AuxiliaryJob limbs) :
    jobTable (reps := reps) H root payload j = H ∘ routed H reps root payload j := by
  have base := originalCells fits H
  cases j with
  | transfer j i => exact transferPoolRoute_exact H _ _ base i root j
  | field r i =>
    dsimp only [jobTable]
    rw [show sha _ (fieldWorld _ _ _ _ _) = _ from fill_at_address fits _ _ r (roleInput r root) _]
    rw [base]
    funext msg
    by_cases h : msg = firstAddress (H ∘ replayAddress 0) (roleInput r root) (roleDST r) <;>
      simp [routed,scalarPoolRoute,h,Function.update_of_ne]
  | bbs i =>
    dsimp only [jobTable]
    rw [bbsSibling_hash_update fits,base]
    change Function.update (H ∘ replayAddress 0) (firstAddress (H ∘ replayAddress 0) payload bbsTag)
      (H (poolKey 2 i 0)) = H ∘ scalarPoolRoute 2 i (firstAddress (H ∘ replayAddress 0) payload bbsTag)
    generalize firstAddress (H ∘ replayAddress 0) payload bbsTag = key
    funext msg
    by_cases h : msg = key <;> simp [scalarPoolRoute,h,Function.update_of_ne]

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
