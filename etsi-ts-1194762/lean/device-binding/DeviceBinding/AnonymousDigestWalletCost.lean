-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousDigestWalletTape
import DeviceBinding.AnonymousDigestSigningCost

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Rewinding
open SharedShaReplay.AuxiliaryCommon Signing.ReplayAuxiliary

variable {honest : Nat} {A : Type}

theorem addressRun_signBudget (route : ByteArray → ByteArray) (P : OracleComp (Ports honest) A)
    (st : Signing.PassLog P256Scalar (SignRequest honest)) (s : Nat) (budget : IsQueryBoundP P (fun q => nativeSignCost q = true) s) :
    IsQueryBoundP (addressRun route P st) (fun q => signCost q = true) s := by
  refine budget.simulateQ_run_StateT_of_step (fun q st => ?_) _
  rcases q with (n | ⟨i,m⟩) | m
  · simp only [addressStep,StateT.run_lift]
    exact isQueryBoundP_bind (n := 0) (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp [signCost,baseCost]))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [addressStep,StateT.run,isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · simp only [addressStep,StateT.run_lift]
    exact isQueryBoundP_bind (n := 0) (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp [signCost,baseCost]))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

theorem walletPass_signBudget (route : ByteArray → ByteArray) (P : OracleComp (WalletClient honest) A)
    (world : fixedTape.World) (shake : LocalShakeCache) (s : Nat)
    (budget : IsQueryBoundP P (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (walletPass route P world shake) (fun q => signCost q = true) s := by
  rw [walletPass,isQueryBoundP_map_iff]
  apply addressRun_signBudget
  apply localRun_signBudget
  rw [walletTape,isQueryBoundP_map_iff]
  exact relay_baseBudget Signing.fixedTapePassImpl Sum.isRight Sum.isRight
    Signing.fixedTapeStep_budget P _ s budget

theorem walletCollect_signBudget (choose : Nat → List (A × WalletLog honest) →
    (ByteArray → ByteArray) × OracleComp (WalletClient honest) A) (s : Nat)
    (budget : ∀ j prev, IsQueryBoundP (choose j prev).2 (fun q => baseCost Sum.isRight q = true) s)
    (T j : Nat) (prev : List (A × WalletLog honest)) (world : fixedTape.World) (shake : LocalShakeCache) :
    IsQueryBoundP (walletCollect choose T j prev world shake) (fun q => signCost q = true) (T*s) := by
  induction T generalizing j prev world shake with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ t ih =>
    rw [walletCollect,Nat.succ_mul,Nat.add_comm (t*s) s]
    exact isQueryBoundP_bind (walletPass_signBudget _ _ world shake s (budget _ _))
      (fun ⟨_,_,_⟩ _ => ih _ _ _ _)

/-- The true ordinary byte signer receives at most the initial pass plus T
additional per-pass budgets across all phases and all indexed keys. -/
theorem walletCollection_signBudget (choose : Nat → List (A × WalletLog honest) →
    (ByteArray → ByteArray) × OracleComp (WalletClient honest) A) (s : Nat)
    (budget : ∀ j prev, IsQueryBoundP (choose j prev).2 (fun q => baseCost Sum.isRight q = true) s)
    (T : Nat) (world : fixedTape.World) (shake : LocalShakeCache) (c : Cache honest) :
    IsQueryBoundP (compiled (walletCollect choose (1+T) 0 [] world shake) c)
      (fun q => nativeSignCost q = true) ((1+T)*s) :=
  compiled_signBudget _ _ _ (walletCollect_signBudget choose s budget _ _ _ _ _)

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
