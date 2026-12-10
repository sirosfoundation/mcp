-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousProducerPreparation

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (embed)

variable {honest controlled L width limbs : Nat} {G1 PK State Nonce A B : Type}

private theorem walletMap (keys : Fin honest → EnrollmentSecret) (f : A → B) (P : OracleComp (WalletClient honest) A)
    (logs : Logs honest) : runWallet keys (f <$> P) logs = (fun z => (f z.1,z.2)) <$> runWallet keys P logs := by
  simp only [runWallet, simulateQ_map, StateT.run_map]

theorem walletBind (keys : Fin honest → EnrollmentSecret) (P : OracleComp (WalletClient honest) A)
    (next : A → OracleComp (WalletClient honest) B) (logs : Logs honest) :
    runWallet keys (P >>= next) logs = (runWallet keys P logs >>= fun z => runWallet keys (next z.1) z.2) := by
  simp only [runWallet, simulateQ_bind, StateT.run_bind]

theorem walletMixed (keys : Fin honest → EnrollmentSecret) (P : OracleComp MixedPublicReads A)
    (logs : Logs honest) : runWallet keys (simulateQ mixedWalletPort P) logs =
      (fun a => (a,logs)) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    rw [simulateQ_bind, walletBind, simulateQ_spec_query, map_bind]
    rcases q with (n | key) | key <;>
      simp only [mixedWalletPort, runWallet, simulateQ_spec_query, walletStep, StateT.run_lift, bind_assoc, pure_bind] at ih ⊢
    all_goals exact bind_congr fun a => ih a

private theorem walletCopiedStep (keys : Fin honest → EnrollmentSecret) (q : (WalletClient honest).Domain)
    (logs : Logs honest) :
    runWallet keys ((walletRecord q).run logs) logs =
      (fun z => ((z.1,z.2),z.2)) <$> ((walletStep keys q).run logs) := by
  rcases q with (n | ⟨who,msg⟩) | ((k | ⟨dst,bytes⟩) | k)
  · simp [walletRecord, runWallet, walletStep, StateT.run_lift, Functor.map_map]
  · change runWallet keys ((fun r => (r,logs.record who msg r)) <$>
      ((WalletClient honest).query (.inl (.inr (who,msg))) : OracleComp (WalletClient honest) _)) logs = _
    rw [walletMap]
    simp only [runWallet, simulateQ_spec_query, walletStep, StateT.run, Signing.DigestReplay.impl,
      embed, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind, map_bind, map_pure]
    apply bind_congr
    intro digest
    apply bind_congr
    intro reply
    rfl
  · simp [walletRecord, runWallet, walletStep, StateT.run_lift, Functor.map_map]
  · simp [walletRecord, runWallet, walletStep, StateT.run_lift, Functor.map_map]
  · simp [walletRecord, runWallet, walletStep, StateT.run_lift, Functor.map_map]

theorem walletCopy_exact_from (keys : Fin honest → EnrollmentSecret) (P : OracleComp (WalletClient honest) A)
    (logs : Logs honest) :
    runWallet keys ((simulateQ walletRecord P).run logs) logs =
      (fun z => ((z.1,z.2),z.2)) <$> runWallet keys P logs := by
  induction P using OracleComp.inductionOn generalizing logs with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, walletBind, walletCopiedStep,
      bind_map_left, walletBind, map_bind]
    simp only [runWallet, simulateQ_spec_query] at ih ⊢
    exact bind_congr fun z => ih z.1 z.2

theorem verifiedMixed (keys : Fin honest → EnrollmentSecret) (P : OracleComp VerifierReads A)
    (logs : Logs honest) :
    runWallet keys (simulateQ Search.verifierPort P) logs = (fun a => (a,logs)) <$> runReader P := by
  induction P using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [runWallet, runReader, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at ih ⊢
    cases q <;> simp only [Search.verifierPort, simulateQ_spec_query, walletStep, StateT.run_lift, bind_assoc, pure_bind]
    all_goals exact bind_congr fun a => ih a

variable [SampleableType Nonce] (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)

/-- The concrete producer's first-run original and its copied full history are
the frozen original as an open public-oracle program. The prefix trace and
memo are discarded only by this projection. -/
theorem prepareView_original (p : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs) :
    (do let keys ← liftComp (sampleHonestKeys honest) MixedPublicReads
        (fun z => z.1.map (fun x => x.1.original)) <$>
          runWallet keys (prepareView I schema chooseControlled pre p read wallet (honestPublicKey ∘ keys)) (fun _ => [])) =
      originalRun I schema p read chooseControlled pre wallet := by
  unfold originalRun
  apply bind_congr
  intro keys
  let next : Option (PublicPrefix schema I.PK G1 State honest controlled) →
      OracleComp MixedPublicReads (Option (Original schema I.PK Nonce G1 honest controlled)) := fun opt => match opt with
    | none => pure none
    | some prepared => do
      let nonce ← liftComp ($ᵗ Nonce) MixedPublicReads
      let (wire,logs) ← runWallet keys (wallet prepared.walletState nonce) (fun _ => [])
      let obs ← runReader (Search.observationRead read p prepared.issuerKey nonce wire)
      pure (some (⟨prepared.registry,prepared.issued,prepared.issuerKey,prepared.domain,p,nonce,obs.wire,obs.accepted,logs⟩ :
        Original schema I.PK Nonce G1 honest controlled))
  have strip :
      (fun z => z.1.map (fun x => x.1.original)) <$>
        runWallet keys (prepareView I schema chooseControlled pre p read wallet (honestPublicKey ∘ keys)) (fun _ => []) =
      (recordPrefix (publicPrefix I schema chooseControlled pre (honestPublicKey ∘ keys)) >>= fun z => next z.1) := by
    unfold prepareView
    rw [walletBind, walletMixed, bind_map_left, map_bind]
    apply bind_congr
    rintro ⟨(_ | prepared),reads⟩
    · rfl
    · dsimp only [next]
      rw [walletBind, walletMixed, bind_map_left, map_bind]
      apply bind_congr
      intro nonce
      rw [walletBind, walletCopy, walletCopy_exact_from, bind_map_left, map_bind]
      have proj := congrArg (fun P => runWallet keys P (fun _ => []))
        (indexedTapePass_originalWallet (wallet prepared.walletState nonce))
      rw [walletMap] at proj
      rw [← proj, bind_map_left]
      apply bind_congr
      rintro ⟨pass,logs⟩
      rw [walletBind, verifiedMixed, bind_map_left, map_bind]
      apply bind_congr
      intro obs
      rfl
  rw [strip, ← bind_map_left, recordPrefix_forget]
  unfold publicPrefix
  rw [bind_assoc]
  apply bind_congr
  intro controlledKeys
  cases h : register (honestPublicKey ∘ keys) controlledKeys with
  | none => rfl
  | some registry =>
    simp only [bind_assoc, pure_bind, next, Search.observationRead_frozen]
    apply bind_congr
    intro key
    apply bind_congr
    rintro ⟨st,issued⟩
    apply bind_congr
    intro nonce
    apply bind_congr
    rintro ⟨wire,logs⟩
    apply bind_congr
    rintro (_ | acc) <;> simp only [pure_bind, bind_assoc]

end DeviceBinding.AnonymousEnrollment.MultiUser
