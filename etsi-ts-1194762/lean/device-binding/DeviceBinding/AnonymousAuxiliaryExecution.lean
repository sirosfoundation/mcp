-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousAuxiliaryCells
import DeviceBinding.AnonymousDigestWalletCost
import DeviceBinding.AnonymousDigestEager

/-! Resolve the publicly computed trial address inside the entire native
schedule. Full pass outputs and per-key logical logs stay in the result. -/
namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon Rewinding Signing.ReplayAuxiliary

variable {honest limbs : Nat} {A : Type}
local notation "Row" => A × WalletLog honest

/-- Runs in Jobs order; history is maintained newest first, as in walletCollect. -/
noncomputable def publicJobs (reps : Nat) (root : BindingDigest) (payload : ByteArray)
    (pick : Nat → List Row → AuxiliaryJob limbs) (P : OracleComp (WalletClient honest) A) :
    Nat → Nat → List Row → fixedTape.World → LocalShakeCache →
      OracleComp (Requests honest) (List Row × fixedTape.World × LocalShakeCache)
  | 0, _, prev, tape, shake => pure (prev,tape,shake)
  | k+1, j, prev, tape, shake => do
    let route ← jobRoute reps root payload (pick j prev)
    let (row,tape',shake') ← walletPass route P tape shake
    publicJobs reps root payload pick P k (j+1) (row::prev) tape' shake'

theorem publicJobs_resolved (H : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (reps : Nat) (root : BindingDigest) (payload : ByteArray) (pick : Nat → List Row → AuxiliaryJob limbs)
    (P : OracleComp (WalletClient honest) A) (T j : Nat) (prev : List Row)
    (tape : fixedTape.World) (shake : LocalShakeCache) :
    simulateQ (resolved H tab) (publicJobs reps root payload pick P T j prev tape shake) =
      simulateQ (resolved H tab)
        (walletCollect (fun i rows => (routed H reps root payload (pick i rows),P)) T j prev tape shake) := by
  induction T generalizing j prev tape shake with
  | zero => rfl
  | succ k ih =>
    simp only [publicJobs, walletCollect, simulateQ_bind, jobRoute_resolved, pure_bind]
    exact bind_congr fun z => ih _ _ _ _

theorem jobRoute_noSigning (reps : Nat) (root : BindingDigest) (payload : ByteArray) (j : AuxiliaryJob limbs) :
    IsQueryBoundP (jobRoute (honest := honest) reps root payload j) (fun u => signCost u = true) 0 := by
  cases j with
  | transfer => exact isQueryBoundP_pure _ _ _
  | field =>
    apply isQueryBoundP_bind (n := 0) (m := 0) _ (fun _ _ => isQueryBoundP_pure _ _ _)
    exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [signCost,baseCost])
  | bbs =>
    apply isQueryBoundP_bind (n := 0) (m := 0) _ (fun _ _ => isQueryBoundP_pure _ _ _)
    exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [signCost,baseCost])

theorem publicJobs_signBudget (reps : Nat) (root : BindingDigest) (payload : ByteArray)
    (pick : Nat → List Row → AuxiliaryJob limbs) (P : OracleComp (WalletClient honest) A) (s : Nat)
    (budget : IsQueryBoundP P (fun q => baseCost Sum.isRight q = true) s)
    (T j : Nat) (prev : List Row) (tape : fixedTape.World) (shake : LocalShakeCache) :
    IsQueryBoundP (publicJobs reps root payload pick P T j prev tape shake)
      (fun q => signCost q = true) (T*s) := by
  induction T generalizing j prev tape shake with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ k ih =>
    rw [publicJobs,Nat.succ_mul,Nat.add_comm (k*s) s,← Nat.zero_add (s + k*s)]
    apply isQueryBoundP_bind (jobRoute_noSigning _ _ _ _)
    intro route _
    exact isQueryBoundP_bind (walletPass_signBudget route P tape shake s budget)
      (fun z _ => ih _ _ _ _)

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
