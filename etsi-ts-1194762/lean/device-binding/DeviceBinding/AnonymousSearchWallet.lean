-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchSigning
import DeviceBinding.AnonymousCollision

/-! Couple the indexed wallet's actual public digest reads and physical
signer logs to the eager reply table at fixed public functions. -/

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Rewinding
open SharedShaReplay.AuxiliaryCommon Signing.ReplayAuxiliary

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable {honest : Nat} {A : Type}

theorem runWallet_fixed (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp (WalletClient honest) A) (logs : Logs honest) :
    fixedPublic sha shake (runWallet keys P logs) =
      (simulateQ (fixedSigner keys sha) (simulateQ (resolve (answersAt sha shake)) P)).run logs := by
  induction P using OracleComp.inductionOn generalizing logs with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [runWallet, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, fixedPublic_bind] at ih ⊢
    rcases t with (n | ⟨who,msg⟩) | ((k | ⟨dst,msg⟩) | k)
    · simp [walletStep, fixedPublic, fixedMixedShake, StateT.run_lift, resolve, Signing.Table.fixed,
        fixedSigner]
      exact bind_congr fun v => ih v logs
    · rw [fixedPublic_sign, Signing.signingRequest_run]
      simp only [resolve, simulateQ_spec_query, fixedSigner, StateT.run, bind_map_left, reply]
      exact bind_congr fun r => ih r _
    · simp [walletStep, fixedPublic, fixedMixedShake, StateT.run_lift, resolve, Signing.Table.fixed,
        answersAt]
      exact ih _ logs
    · simp [walletStep, fixedPublic, fixedMixedShake, StateT.run_lift, resolve_embed, nativeExpand_fixed,
        resolve, answersAt]
      exact ih _ logs
    · simp [walletStep, fixedPublic, fixedMixedShake, StateT.run_lift, resolve, answersAt]
      exact ih _ logs

/-- Joint output and all physical per-key logs of the actual wallet
interpreter on the full forwarded schedule. -/
theorem live_eq_runWallet (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp (IndexedReplies honest) A)
    (cache : Signing.SigningCache P256Scalar (SignRequest honest)) (logs : Logs honest) :
    live keys sha P cache logs =
      fixedPublic sha shake (runWallet keys (embed ((simulateQ Signing.Table.forward P).run cache)) logs) := by
  rw [runWallet_fixed, resolve_embed]
  rfl

/-- After fixing the physical public functions, the actual multi-key wallet
and signer evaluate every view requested by the replay coordinator on the
same private tape and signing table. This joint law retains the coordinator's
output and count. The previous theorem retains the wallet's physical histories. -/
theorem runWallet_schedule_eager {Q B : Type} [Finite Q]
    (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (views : Q → PublicAnswers)
    (P : OracleComp (WalletClient honest) A)
    (alg : OracleComp (unifSpec + rerunSpec Q (A × Signing.Log P256Scalar (SignRequest honest))) B)
    (logs : Logs honest) :
    let passes := fun i => openPass (views i) P
    let prog := (simulateQ Signing.Table.forward (Signing.fixedTapeSchedule passes alg)).run (fun _ => none)
    ∃ addresses : List (Nat × SignRequest honest),
      ((fun z => z.1.1) <$> fixedPublic sha shake (runWallet keys (embed prog) logs)) =ᵈ
      (do let c ← Signing.Table.prefill (fun k : Nat × SignRequest honest => reply keys sha k.2)
            addresses (fun _ => none)
          let family ← fixedTape.eagerTable (fun i =>
            simulateQ (Signing.Table.fixed (fun k => (c k).getD none)) (passes i))
          (simulateQ ((Rewinding.coins : QueryImpl unifSpec (StateT Nat ProbComp)) + counted family) alg).run 0) := by
  simpa only [← live_eq_runWallet] using schedule_eager keys sha views P alg logs

end DeviceBinding.AnonymousEnrollment.Search
