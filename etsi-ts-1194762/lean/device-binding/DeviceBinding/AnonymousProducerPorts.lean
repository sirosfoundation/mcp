-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousMultiUserSigning
import DeviceBinding.AnonymousCollisionRetryRead

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (baseCost)

variable {honest : Nat} {A : Type}

/-- Route public coins, raw SHA and SHAKE from registration or issuance into
the replay's ordinary wallet ports. -/
def mixedWalletPort : QueryImpl MixedPublicReads (OracleComp (WalletClient honest))
  | .inl (.inl n) => (WalletClient honest).query (.inl (.inl n))
  | .inl (.inr msg) => (WalletClient honest).query (.inr (.inl (.inl msg)))
  | .inr msg => (WalletClient honest).query (.inr (.inr msg))

def rawNativePort : QueryImpl Raw (OracleComp (Ports honest))
  | .inl n => (Ports honest).query (.inl (.inl n))
  | .inr msg => (Ports honest).query (.inr msg)

abbrev LocalShakeCache := Signing.Table.Cache ByteArray Prefix128

/-- Only SHAKE is sampled by the client. A cache miss draws a fresh word
from its own coins, and a hit reuses the saved word. Every XMD is expanded
onto the challenger SHA port and every signing query forwards the original bytes. -/
noncomputable def localStep : QueryImpl (WalletClient honest)
    (StateT LocalShakeCache (OracleComp (Ports honest)))
  | .inl base => StateT.lift ((Ports honest).query (.inl base))
  | .inr (.inl (.inl msg)) => StateT.lift ((Ports honest).query (.inr msg))
  | .inr (.inl (.inr (dst,msg))) => StateT.lift
      (simulateQ rawNativePort (bbsScalarView <$> nativeExpand msg dst))
  | .inr (.inr msg) => fun cache => match cache msg with
    | some word => pure (word, cache)
    | none => do
      let word ← liftComp ($ᵗ Prefix128) (Ports honest)
      pure (word, Function.update cache msg (some word))

noncomputable def localRun (P : OracleComp (WalletClient honest) A) (cache : LocalShakeCache) :
    OracleComp (Ports honest) (A × LocalShakeCache) :=
  (simulateQ localStep P).run cache

noncomputable def clientProgram (P : OracleComp (WalletClient honest) A) : OracleComp (Ports honest) A :=
  Prod.fst <$> localRun P (fun _ => none)

def nativeSignCost (q : (Ports honest).Domain) : Bool := baseCost Sum.isRight q

private theorem rawNoSign (P : OracleComp Raw A) :
    IsQueryBoundP (simulateQ (rawNativePort (honest := honest)) P) (fun q => nativeSignCost q = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, ← Nat.zero_add 0]
    apply isQueryBoundP_bind (m := 0) _ (fun r _ => ih r)
    cases q <;> exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [nativeSignCost,baseCost])

private theorem coinsNoSign (P : ProbComp A) :
    IsQueryBoundP (liftComp P (Ports honest)) (fun q => nativeSignCost q = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query, ← Nat.zero_add 0]
    apply isQueryBoundP_bind (m := 0) _ (fun r _ => ih r)
    exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [nativeSignCost,baseCost])

theorem localRun_signBudget (P : OracleComp (WalletClient honest) A) (cache : LocalShakeCache) (s : Nat)
    (budget : IsQueryBoundP P (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (localRun P cache) (fun q => nativeSignCost q = true) s := by
  refine budget.simulateQ_run_StateT_of_step (fun q cache => ?_) _
  rcases q with (n | req) | ((msg | ⟨dst,msg⟩) | msg)
  · change IsQueryBoundP ((StateT.lift ((Ports honest).query (.inl (.inl n))) : StateT LocalShakeCache (OracleComp (Ports honest)) _).run cache) _ 0
    rw [StateT.run_lift, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp [nativeSignCost,baseCost]))
      (fun r _ => isQueryBoundP_pure _ _ 0)
  · change IsQueryBoundP ((StateT.lift ((Ports honest).query (.inl (.inr req))) : StateT LocalShakeCache (OracleComp (Ports honest)) _).run cache) _ 1
    rw [StateT.run_lift]
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun r _ => isQueryBoundP_pure _ _ 0)
  · change IsQueryBoundP ((StateT.lift ((Ports honest).query (.inr msg)) : StateT LocalShakeCache (OracleComp (Ports honest)) _).run cache) _ 0
    rw [StateT.run_lift, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp [nativeSignCost,baseCost]))
      (fun r _ => isQueryBoundP_pure _ _ 0)
  · simp only [localStep, StateT.run_lift, baseCost, Bool.false_eq_true, ite_false]
    exact isQueryBoundP_bind (m := 0) (rawNoSign _) (fun r _ => isQueryBoundP_pure _ _ 0)
  · simp only [localStep, StateT.run, baseCost, Bool.false_eq_true, ite_false]
    split
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_bind (m := 0) (coinsNoSign _) (fun r _ => isQueryBoundP_pure _ _ 0)

theorem clientProgram_signBudget (P : OracleComp (WalletClient honest) A) (s : Nat)
    (budget : IsQueryBoundP P (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (clientProgram P) (fun q => nativeSignCost q = true) s := by
  rw [clientProgram, isQueryBoundP_map_iff]
  exact localRun_signBudget P _ s budget

def walletRecord : QueryImpl (WalletClient honest) (StateT (Logs honest) (OracleComp (WalletClient honest)))
  | .inl (.inr (who,msg)) => fun logs => (fun r => (r,logs.record who msg r)) <$>
      ((WalletClient honest).query (.inl (.inr (who,msg))) : OracleComp (WalletClient honest) _)
  | q => StateT.lift ((WalletClient honest).query q)

def walletCopy (P : OracleComp (WalletClient honest) A) : OracleComp (WalletClient honest) (A × Logs honest) :=
  (simulateQ walletRecord P).run (fun _ => [])

end DeviceBinding.AnonymousEnrollment.MultiUser
