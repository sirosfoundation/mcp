-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousDigestSigningPass

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Rewinding
open SharedShaReplay.AuxiliaryCommon Signing.ReplayAuxiliary

variable {honest : Nat} {A : Type}

def signCost (q : (Requests honest).Domain) : Bool := baseCost Sum.isRight q

private theorem coinsZero (P : ProbComp A) :
    IsQueryBoundP (simulateQ (ownCoin (honest := honest)) P) (fun u => signCost u = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp [signCost,baseCost]))
      (fun r _ => ih r)

theorem pass_signBudget (route : ByteArray → ByteArray) (P : OracleComp (Ports honest) A)
    (world : fixedTape.World) (s : Nat) (budget : IsQueryBoundP P (fun q => nativeSignCost q = true) s) :
    IsQueryBoundP (pass route P world) (fun q => signCost q = true) s := by
  rw [pass,isQueryBoundP_map_iff]
  refine budget.simulateQ_run_StateT_of_step (fun q st => ?_) _
  rcases q with (n | ⟨i,m⟩) | m
  · simp only [passStep,StateT.run,isQueryBoundP_map_iff]
    exact coinsZero _
  · simp only [passStep,StateT.run,isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · simp only [passStep,StateT.run_lift]
    exact isQueryBoundP_bind (n := 0) (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp [signCost,baseCost]))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

theorem collect_signBudget (choose : Nat → List (A × WalletLog honest) →
    (ByteArray → ByteArray) × OracleComp (Ports honest) A)
    (s : Nat) (budget : ∀ j prev, IsQueryBoundP (choose j prev).2 (fun q => nativeSignCost q = true) s)
    (T j : Nat) (prev : List (A × WalletLog honest)) (world : fixedTape.World) :
    IsQueryBoundP (collect choose T j prev world) (fun q => signCost q = true) (T*s) := by
  induction T generalizing j prev world with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ t ih =>
    rw [collect,Nat.succ_mul,Nat.add_comm (t*s) s]
    exact isQueryBoundP_bind (pass_signBudget _ _ world s (budget _ _)) (fun ⟨_,_⟩ _ => ih _ _ _)

theorem compiled_signBudget (P : OracleComp (Requests honest) A) (c : Cache honest) (s : Nat)
    (budget : IsQueryBoundP P (fun q => signCost q = true) s) :
    IsQueryBoundP (compiled P c) (fun q => nativeSignCost q = true) s := by
  refine budget.simulateQ_run_StateT_of_step (fun q st => ?_) _
  rcases q with (n | req) | m
  · simp only [forward,StateT.run_lift]
    exact isQueryBoundP_bind (n := 0) (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp [nativeSignCost,baseCost]))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [forward,StateT.run]
    apply isQueryBoundP_bind (n := 0) (m := 1) ((isQueryBoundP_query_iff _ _ 0).2 (by simp [nativeSignCost,baseCost]))
    intro digest _
    split
    · exact isQueryBoundP_pure _ _ 1
    · exact isQueryBoundP_bind (n := 1) (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
        (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [forward,StateT.run_lift]
    exact isQueryBoundP_bind (n := 0) (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp [nativeSignCost,baseCost]))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- Across the original and every auxiliary pass, physical sign queries are
bounded by the sum of the pass budgets, including refused replies. -/
theorem collection_signBudget (choose : Nat → List (A × WalletLog honest) →
    (ByteArray → ByteArray) × OracleComp (Ports honest) A)
    (s : Nat) (budget : ∀ j prev, IsQueryBoundP (choose j prev).2 (fun q => nativeSignCost q = true) s)
    (T : Nat) (c : Cache honest) (world : fixedTape.World) :
    IsQueryBoundP (compiled (collect choose (1+T) 0 [] world) c) (fun q => nativeSignCost q = true) ((1+T)*s) :=
  compiled_signBudget _ c _ (collect_signBudget choose s budget _ _ _ _)

/-- A direct native SHA lookup is made for every routed SHA call or logical
signing call. A cache miss additionally forwards one byte-signing call, whose
internal digest lookup belongs to the physical challenger. -/
def shaCost (q : (Requests honest).Domain) : Bool :=
  match q with
  | .inl (.inl _) => false
  | _ => true

theorem compiled_rawBudget (P : OracleComp (Requests honest) A) (c : Cache honest) (h : Nat)
    (budget : IsQueryBoundP P (fun q => shaCost q = true) h) :
    IsQueryBoundP (compiled P c) (fun q => q.isRight = true) h := by
  refine budget.simulateQ_run_StateT_of_step (fun q st => ?_) _
  rcases q with (n | req) | m
  · simp only [forward,StateT.run_lift]
    exact isQueryBoundP_bind (n := 0) (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [forward,StateT.run]
    apply isQueryBoundP_bind (n := 1) (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
    intro digest _
    split
    · exact isQueryBoundP_pure _ _ 0
    · exact isQueryBoundP_bind (n := 0) (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
        (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [forward,StateT.run_lift]
    exact isQueryBoundP_bind (n := 1) (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
