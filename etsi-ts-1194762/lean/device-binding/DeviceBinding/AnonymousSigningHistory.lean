-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousEnrollmentGame

/-! # Per-device physical signing histories

Factoring a prefix out of a run of the indexed signer does not change any
oracle query, reply or continuation. The remaining suffixes are produced
by the physical calls of the program being run.
-/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (embed)

private local instance : Module P256Scalar P256Point :=
  p256ScalarModule p256_order_annihilates

variable {honest : Nat}

def Logs.append (before after : Logs honest) : Logs honest :=
  fun who => before who ++ after who

private theorem record_append (before after : Logs honest) (who : Fin honest)
    (msg : ByteArray) (reply : Option (Signing.Signature P256Scalar)) :
    (before.append after).record who msg reply = before.append (after.record who msg reply) := by
  funext i
  by_cases h : i = who
  · subst i
    cases reply <;> simp [Logs.record, Logs.append, Signing.advanceLog, List.append_assoc]
  · simp [Logs.record, Logs.append, Function.update_of_ne h]

private theorem walletStep_append (keys : Fin honest → EnrollmentSecret)
    (q : (WalletClient honest).Domain) (before after : Logs honest) :
    (walletStep keys q).run (before.append after) =
      (fun z => (z.1, before.append z.2)) <$> (walletStep keys q).run after := by
  rcases q with (n | ⟨who, msg⟩) | ((k | ⟨dst, msg⟩) | k)
  · simp [walletStep, StateT.run_lift]
  · simp only [walletStep, StateT.run, Signing.DigestReplay.impl, embed, simulateQ_bind,
      simulateQ_pure, bind_assoc, pure_bind, map_bind, map_pure]
    apply bind_congr
    intro digest
    apply bind_congr
    intro reply
    exact congrArg (fun l : Logs honest => pure (reply, l)) (record_append before after who msg reply)
  · simp [walletStep, StateT.run_lift]
  · simp [walletStep, StateT.run_lift]
  · simp [walletStep, StateT.run_lift]

theorem runWallet_append (keys : Fin honest → EnrollmentSecret) {A : Type}
    (program : OracleComp (WalletClient honest) A) (before after : Logs honest) :
    runWallet keys program (before.append after) =
      (fun z => (z.1, before.append z.2)) <$> runWallet keys program after := by
  induction program using OracleComp.inductionOn generalizing after with
  | pure a => simp [runWallet]
  | query_bind q cont ih =>
    simp only [runWallet, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at ih ⊢
    rw [walletStep_append, bind_map_left]
    exact bind_congr fun z => ih z.1 z.2

/-- In particular, keeping a snapshot of the original log and running the
physical replay calls from empty suffixes gives exactly the full log that
continuation from the snapshot would have produced, for every honest key. -/
theorem runWallet_fromSnapshot (keys : Fin honest → EnrollmentSecret) {A : Type}
    (physicalCalls : OracleComp (WalletClient honest) A) (snapshot : Logs honest) :
    runWallet keys physicalCalls snapshot =
      (fun z => (z.1, (LogViews.mk snapshot z.2).full)) <$>
        runWallet keys physicalCalls (fun _ => []) := by
  have empty : snapshot.append (fun _ => []) = snapshot := by
    funext i
    exact List.append_nil _
  have split := runWallet_append keys physicalCalls snapshot (fun _ => [])
  rw [empty] at split
  exact split

end DeviceBinding.AnonymousEnrollment
