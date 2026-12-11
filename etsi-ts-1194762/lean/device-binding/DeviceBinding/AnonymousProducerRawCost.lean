-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousProducerTotalCost

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (auxCost)

variable {honest : Nat} {A : Type}

private theorem coinSHA (P : ProbComp A) :
    IsQueryBoundP (liftComp P (Ports honest)) (fun q => q.isRight = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query, ← Nat.zero_add 0]
    apply isQueryBoundP_bind (m := 0) _ (fun r _ => ih r)
    exact (isQueryBoundP_query_iff _ _ 0).2 (by simp)

private theorem xmdSHA (msg dst : ByteArray) :
    IsQueryBoundP (simulateQ (rawNativePort (honest := honest)) (bbsScalarView <$> nativeExpand msg dst))
      (fun q => q.isRight = true) 3 := by
  simp only [nativeExpand, expand, raw, simulateQ_map, isQueryBoundP_map_iff, simulateQ_bind,
    simulateQ_pure, simulateQ_spec_query, rawNativePort]
  apply isQueryBoundP_bind (n := 1) (m := 2) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
  intro b0 _
  apply isQueryBoundP_bind (n := 1) (m := 1) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
  intro b1 _
  exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)) (fun _ _ => isQueryBoundP_pure _ _ 0)

private theorem localStepSHA (q : (WalletClient honest).Domain) (cache : LocalShakeCache) :
    IsQueryBoundP ((localStep q).run cache) (fun u => u.isRight = true) (if publicCost q = true then 3 else 0) := by
  rcases q with base | ((msg | ⟨dst,msg⟩) | addr)
  · change IsQueryBoundP ((StateT.lift ((Ports honest).query (.inl base)) : StateT LocalShakeCache (OracleComp (Ports honest)) _).run cache) _ 0
    rw [StateT.run_lift, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp)) (fun _ _ => isQueryBoundP_pure _ _ 0)
  · change IsQueryBoundP ((StateT.lift ((Ports honest).query (.inr msg)) : StateT LocalShakeCache (OracleComp (Ports honest)) _).run cache) _ 3
    rw [StateT.run_lift]
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 3).2 (fun _ => by decide)) (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [localStep, StateT.run_lift, publicCost, auxCost, ite_true]
    exact isQueryBoundP_bind (m := 0) (xmdSHA _ _) (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [localStep, StateT.run, publicCost, auxCost, ite_true]
    split
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_bind (n := 0) (m := 3) (coinSHA _) (fun _ _ => isQueryBoundP_pure _ _ _)

/-- Logical XMD reads make three physical SHA requests. Raw SHA reads make
one and locally sampled SHAKE makes zero; three times the aggregate logical
budget is a uniform upper bound for the native client's direct SHA port. -/
theorem localRun_shaBudget (P : OracleComp (WalletClient honest) A) (h : Nat)
    (cache : LocalShakeCache)
    (budget : IsQueryBoundP P (fun q => publicCost q = true) h) :
    IsQueryBoundP (localRun P cache) (fun q => q.isRight = true) (3*h) := by
  induction P using OracleComp.inductionOn generalizing h cache with
  | pure a => simp [localRun]
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    simp only [localRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
    by_cases counted : publicCost q = true
    · have positive := budget.1.resolve_left (not_not.mpr counted)
      have total : 3 + 3*(h-1) = 3*h := by omega
      rw [← total]
      apply isQueryBoundP_bind (by simpa only [counted,ite_true] using localStepSHA q cache)
      exact fun z _ => ih z.1 _ z.2 (by simpa [counted] using budget.2 z.1)
    · rw [← Nat.zero_add (3*h)]
      apply isQueryBoundP_bind (by simpa [counted] using localStepSHA q cache)
      exact fun z _ => ih z.1 _ z.2 (by simpa [counted] using budget.2 z.1)

theorem clientProgram_shaBudget (P : OracleComp (WalletClient honest) A) (h : Nat)
    (budget : IsQueryBoundP P (fun q => publicCost q = true) h) :
    IsQueryBoundP (clientProgram P) (fun q => q.isRight = true) (3*h) := by
  rw [clientProgram, isQueryBoundP_map_iff]
  exact localRun_shaBudget P h _ budget

end DeviceBinding.AnonymousEnrollment.MultiUser
