-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousProducerMixedState

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (embed)

variable {honest : Nat} {A B : Type}

private theorem run_map (keys : Fin honest → EnrollmentSecret) (f : A → B) (P : OracleComp (Ports honest) A)
    (logs : Logs honest) : run keys (f <$> P) logs = (fun z => (f z.1,z.2)) <$> run keys P logs := by
  simp only [run, simulateQ_map, StateT.run_map]

private theorem rawThroughNative (keys : Fin honest → EnrollmentSecret) (P : OracleComp Raw A)
    (logs : Logs honest) : run keys (simulateQ rawNativePort P) logs = (fun a => (a,logs)) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, run_bind, map_bind]
    cases q <;> simp only [rawNativePort, run, simulateQ_spec_query, step, StateT.run, answer,
      updated, raw, bind_map_left] at ih ⊢
    all_goals exact bind_congr fun a => ih a

private theorem nativeCoins (keys : Fin honest → EnrollmentSecret) (P : ProbComp A) (logs : Logs honest) :
    run keys (liftComp P (Ports honest)) logs = (fun a => (a,logs)) <$> liftComp P Raw := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_bind, run_bind, liftComp_query, liftComp_query, map_bind]
    change run keys ((Ports honest).query (.inl (.inl q))) logs >>= _ = _
    simp only [run, simulateQ_spec_query, step, StateT.run, answer, updated] at ih ⊢
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at ih ⊢
    exact bind_congr fun a => ih a

private theorem local_bind (P : OracleComp (WalletClient honest) A) (next : A → OracleComp (WalletClient honest) B)
    (shake : LocalShakeCache) : localRun (P >>= next) shake =
      (localRun P shake >>= fun z => localRun (next z.1) z.2) := by
  simp only [localRun, simulateQ_bind, StateT.run_bind]

private theorem wallet_bind (keys : Fin honest → EnrollmentSecret) (P : OracleComp (WalletClient honest) A)
    (next : A → OracleComp (WalletClient honest) B) (logs : Logs honest) :
    runWallet keys (P >>= next) logs = (runWallet keys P logs >>= fun z => runWallet keys (next z.1) z.2) := by
  simp only [runWallet, simulateQ_bind, StateT.run_bind]

private def rearrange (z : ((A × LocalShakeCache) × Logs honest) × Cache) :
    ((A × Logs honest) × Cache) × LocalShakeCache :=
  (((z.1.1.1,z.1.2),z.2),z.1.1.2)

private noncomputable def localTrace (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (WalletClient honest) A) (logs : Logs honest) (sha : Cache) (shake : LocalShakeCache) :=
  rearrange <$> runPublic (run keys (localRun P shake) logs) sha

private theorem localTrace_bind (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (WalletClient honest) A) (next : A → OracleComp (WalletClient honest) B)
    (logs : Logs honest) (sha : Cache) (shake : LocalShakeCache) :
    localTrace keys (P >>= next) logs sha shake =
      (localTrace keys P logs sha shake >>= fun z => localTrace keys (next z.1.1.1) z.1.1.2 z.1.2 z.2) := by
  simp only [localTrace, local_bind, run_bind, rawRun_bind, map_bind, bind_map_left]
  rfl

private theorem localNative_only (P : OracleComp (Ports honest) A) (shake : LocalShakeCache) :
    localRun (simulateQ walletPort P) shake = (fun a => (a,shake)) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, local_bind, map_bind]
    cases q <;> simp only [walletPort, localRun, simulateQ_spec_query, localStep, StateT.run_lift, bind_assoc,
      pure_bind] at ih ⊢
    all_goals exact bind_congr fun r => ih r

private theorem native_only (keys : Fin honest → EnrollmentSecret) (P : OracleComp (Ports honest) A)
    (logs : Logs honest) (sha : Cache) (shake : LocalShakeCache) :
    evalMixed (runWallet keys (simulateQ walletPort P) logs) sha shake =
      localTrace keys (simulateQ walletPort P) logs sha shake := by
  rw [runWallet_eq_native, evalMixed_raw, localTrace, localNative_only, run_map, rawRun_map, Functor.map_map]
  rfl

private theorem raw_only (keys : Fin honest → EnrollmentSecret) (P : OracleComp Raw A)
    (logs : Logs honest) (sha : Cache) (shake : LocalShakeCache) :
    evalMixed ((fun a => (a,logs)) <$> embed P) sha shake =
      rearrange <$> runPublic (run keys ((fun a => (a,shake)) <$> simulateQ rawNativePort P) logs) sha := by
  rw [evalMixed_map, evalMixed_raw, run_map, rawThroughNative]
  simp only [rawRun_map, Functor.map_map]
  rfl

private theorem shake_only (keys : Fin honest → EnrollmentSecret) (key : ByteArray)
    (logs : Logs honest) (sha : Cache) (shake : LocalShakeCache) :
    evalMixed ((fun a => (a,logs)) <$> (MixedPublicReads.query (.inr key) : OracleComp MixedPublicReads _)) sha shake =
      localTrace keys ((WalletClient honest).query (.inr (.inr key))) logs sha shake := by
  rw [evalMixed_map, evalMixed_shake, localTrace]
  simp only [localRun, simulateQ_spec_query, localStep, StateT.run, Signing.Table.impl]
  cases h : shake key with
  | some word =>
    simp [run, runPublic, rearrange]
  | none =>
    simp only [bind_pure_comp, run_map, nativeCoins, rawRun_map, rawRun_coins, Functor.map_map]
    rfl

private theorem single (keys : Fin honest → EnrollmentSecret) (q : (WalletClient honest).Domain)
    (logs : Logs honest) (sha : Cache) (shake : LocalShakeCache) :
    evalMixed (runWallet keys ((WalletClient honest).query q) logs) sha shake =
      localTrace keys ((WalletClient honest).query q) logs sha shake := by
  rcases q with p | ((k | ⟨dst,bytes⟩) | k)
  · simpa only [simulateQ_spec_query, walletPort] using native_only keys
      ((Ports honest).query (.inl p)) logs sha shake
  · simpa only [simulateQ_spec_query, walletPort] using native_only keys
      ((Ports honest).query (.inr k)) logs sha shake
  · simp only [runWallet, simulateQ_spec_query, walletStep, StateT.run_lift, bind_pure_comp, localTrace,
      localRun, localStep]
    exact raw_only keys (bbsScalarView <$> nativeExpand bytes dst) logs sha shake
  · simp only [runWallet, simulateQ_spec_query, walletStep, StateT.run_lift, bind_pure_comp]
    exact shake_only keys k logs sha shake

/-- All three histories coincide on every program: SHA cells, SHAKE cells and
the chronological physical signing log at every honest key. -/
theorem localRun_coupling (keys : Fin honest → EnrollmentSecret) (P : OracleComp (WalletClient honest) A)
    (logs : Logs honest) (sha : Cache) (shake : LocalShakeCache) :
    evalMixed (runWallet keys P logs) sha shake =
      (fun z => (((z.1.1.1,z.1.2),z.2),z.1.1.2)) <$> runPublic (run keys (localRun P shake) logs) sha := by
  change _ = localTrace keys P logs sha shake
  induction P using OracleComp.inductionOn generalizing logs sha shake with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [wallet_bind, evalMixed_bind, single, localTrace_bind]
    exact bind_congr fun z => ih z.1.1.1 z.1.1.2 z.1.2 z.2

/-- The locally sampled SHAKE game and the frozen mixed-wallet game are equal
as closed probability programs, jointly on the returned result and all signing logs. -/
theorem clientProgram_coupling (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (WalletClient honest) A) (logs : Logs honest) (sha : Cache) :
    runMixedPublic (runWallet keys P logs) sha =
      Signing.Table.run (fun _ => $ᵗ BindingDigest) (run keys (clientProgram P) logs) sha := by
  rw [frozenMixed_projection, localRun_coupling]
  simp only [clientProgram, run_map, Signing.Table.run, runPublic, simulateQ_map, StateT.run_map, Functor.map_map]

end DeviceBinding.AnonymousEnrollment.MultiUser
