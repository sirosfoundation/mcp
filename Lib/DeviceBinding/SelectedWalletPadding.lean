-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LazyEnrolledAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork CanonicalFourSlot Socket

/-- After the wallet returns its original presentation, read the two fixed auxiliary
challenge addresses. These reads preserve the original bytes and never call the signer. -/
def padWallet {Out : Type} (payload : Fin 2 → ByteArray) (wallet : OracleComp Client Out) :
    OracleComp Client (Out × (Fin 2 → Nat)) := do
  let o ← wallet
  let a ← scalar (mixedScalarDST 1, payload 0)
  let b ← scalar (mixedScalarDST 2, payload 1)
  pure (o, ![a,b])

def padAnswer (table : ByteArray → BindingDigest) (payload : Fin 2 → ByteArray) (i : Fin 2) : Nat :=
  bbsScalarView (toFieldWord (fixedExpand table (payload i) (mixedScalarDST i.succ)))

/-- The transformation is equality of physical oracle programs for every public table.
Consequently every signing handler sees the same sequence of queries and the same original output. -/
theorem padWallet_fixed {Out : Type} (payload : Fin 2 → ByteArray) (wallet : OracleComp Client Out)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    fixedClient table shake (padWallet payload wallet) =
      (fun o => (o, padAnswer table payload)) <$> fixedClient table shake wallet := by
  have two : ![padAnswer table payload 0,padAnswer table payload 1] = padAnswer table payload := by
    funext i; fin_cases i <;> rfl
  simp only [fixedClient,padWallet,scalar,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,
    fixedClientImpl,pure_bind,map_eq_bind_pure_comp,Function.comp_def]
  apply congrArg (fun f => simulateQ (fixedClientImpl table shake) wallet >>= f)
  funext o
  exact congrArg (fun v => pure (o,v)) two

theorem padWallet_sha {Out : Type} {q : Nat} (payload : Fin 2 → ByteArray) (wallet : OracleComp Client Out)
    (budget : PFunctor.FreeM.IsChargeBound wallet clientShaCharge q) :
    PFunctor.FreeM.IsChargeBound (padWallet payload wallet) clientShaCharge (q+6) := by
  have lookup (key : InnerDigestNative.ScalarKey) : PFunctor.FreeM.IsChargeBound (scalar key) clientShaCharge 3 := by
    unfold scalar
    rw [OracleComp.liftM_def,PFunctor.FreeM.isChargeBound_liftObj_iff]
    change 3 ≤ 3
    exact le_rfl
  apply budget.bind
  intro o
  exact (lookup _).bind (B₂ := 3) fun a =>
    (lookup _).bind (B₂ := 0) fun b => PFunctor.FreeM.isChargeBound_pure (o,![a,b])

private theorem padWallet_bound {Out : Type} {q : Nat} (payload : Fin 2 → ByteArray) (wallet : OracleComp Client Out)
    (p : Client.Domain → Prop) [DecidablePred p]
    (exempt : ∀ key : InnerDigestNative.ScalarKey, ¬p (.inr (.inl (.inr key))))
    (budget : IsQueryBoundP wallet p q) : IsQueryBoundP (padWallet payload wallet) p q := by
  have lookup (key : InnerDigestNative.ScalarKey) : IsQueryBoundP (scalar key) p 0 :=
    (isQueryBoundP_query_iff _ _ 0).2 (fun h => False.elim (exempt key h))
  exact isQueryBoundP_bind (n := q) (m := 0) budget fun o _ =>
    isQueryBoundP_bind (n := 0) (m := 0) (lookup _) fun a _ =>
      isQueryBoundP_bind (n := 0) (m := 0) (lookup _) fun b _ => isQueryBoundP_pure _ _ 0

theorem padWallet_shake {Out : Type} {q : Nat} (payload : Fin 2 → ByteArray) (wallet : OracleComp Client Out)
    (budget : IsQueryBoundP wallet asksShake q) : IsQueryBoundP (padWallet payload wallet) asksShake q :=
  padWallet_bound payload wallet asksShake (fun _ => id) budget

theorem padWallet_sign {Out : Type} {s : Nat} (payload : Fin 2 → ByteArray) (wallet : OracleComp Client Out)
    (budget : IsQueryBoundP wallet (fun t => physicalSignCost t = true) s) :
    IsQueryBoundP (padWallet payload wallet) (fun t => physicalSignCost t = true) s :=
  padWallet_bound payload wallet _ (fun _ => Bool.noConfusion) budget

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
