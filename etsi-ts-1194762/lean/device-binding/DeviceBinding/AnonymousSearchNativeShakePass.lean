-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchRegisteredRun
import DeviceBinding.AnonymousSearchCoupling

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Rewinding
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting MultiUser.DigestSigning Signing.ReplayAuxiliary
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {honest : Nat} {A : Type}

def cellsAt (H : ByteArray → BindingDigest) (tab : Key honest → Reply) : Cells honest :=
  fun k => tab (k.1,k.2.1,k.2.2,H k.2.2)

private def indexStep : QueryImpl (IndexedPhysical honest)
    (StateT (IndexedLog honest) (OracleComp (IndexedReplies honest)))
  | .inl n => StateT.lift ((IndexedReplies honest).query (.inl n))
  | .inr req => fun log => (fun r => (r,Signing.advanceLog log req r)) <$>
      ((IndexedReplies honest).query (.inr (log.1,req)) : OracleComp (IndexedReplies honest) _)

private theorem wallet_atCells (H : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (tab : Key honest → Reply)
    (P : OracleComp (WalletClient honest) A) (log : IndexedLog honest) :
    simulateQ (Signing.Table.fixed (cellsAt H tab))
      ((simulateQ indexStep (simulateQ (resolve (answersAt H shake)) P)).run log) =
      (simulateQ (walletFixed H shake tab) P).run log := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind] at ih ⊢
    rcases t with (n | req) | q
    · simp [resolve,indexStep,walletFixed,signed,StateT.run_lift,Signing.Table.fixed,ih]
    · simp only [resolve,simulateQ_spec_query,indexStep,StateT.run,simulateQ_map,Signing.Table.fixed,
        map_pure,pure_bind,walletFixed,signed,cellsAt]
      exact ih _ _
    · change (pure (answersAt H shake q,log) >>= fun z => _) = _
      exact ih _ log

/-- At the unchanged SHA table of an original/SHAKE pass the genuine
digest-sensitive signer is exactly the indexed signing family at those
logical messages' actual SHA. The full logical signing log is retained. -/
theorem signedPass_cellsAt (H : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (tab : Key honest → Reply)
    (P : OracleComp (WalletClient honest) A) :
    signedPass H tab (simulateQ (nativeAt shake) P) =
      simulateQ (Signing.Table.fixed (cellsAt H tab)) (Search.openPass (answersAt H shake) P) := by
  rw [signedPass,← fixed_native,Search.openPass,simulateQ_map]
  exact congrArg (fun Q => (fun z : A × IndexedLog honest => (z.1,z.2.2)) <$> Q)
    (wallet_atCells H shake tab P (0,[])).symm

theorem nativeAt_patched (shake : ByteArray → Prefix128) (addr : ByteArray) (word : Prefix128)
    (P : OracleComp (WalletClient honest) A) :
    simulateQ (nativeAt shake) (simulateQ (shakeStep addr word) P) =
      simulateQ (nativeAt (Function.update shake addr word)) P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [simulateQ_bind,simulateQ_spec_query]
    rcases t with q | (q | msg)
    · simp [shakeStep,nativeAt,ih]
    · cases q <;> simp [shakeStep,nativeAt,ih]
    · by_cases eq : msg = addr
      · subst msg
        simp [shakeStep,nativeAt,ih]
      · simp [shakeStep,nativeAt,eq,Function.update_of_ne,ih]

end DeviceBinding.AnonymousEnrollment.Search
