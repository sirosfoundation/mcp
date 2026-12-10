-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSigningHistory
import DeviceBinding.SharedShaPublicSimulator

/-! # Multi-user strong ECDSA with one public SHA-256 table -/

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec ENNReal SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (embed)

private local instance : Module P256Scalar P256Point :=
  p256ScalarModule p256_order_annihilates

set_option maxRecDepth 8192

variable {honest : Nat} {A B : Type}

/-- Coins, indexed signing on exact bytes, and arbitrary public SHA queries. -/
abbrev Ports (honest : Nat) :=
  (unifSpec + ((Fin honest × ByteArray) →ₒ Option (Signing.Signature P256Scalar))) +
    (ByteArray →ₒ BindingDigest)

def updated (logs : Logs honest) (q : (Ports honest).Domain) : (Ports honest).Range q → Logs honest :=
  match q with
  | .inl (.inr (who,msg)) => fun reply => logs.record who msg reply
  | _ => fun _ => logs

/-- All honest signers use the same raw SHA port. Each signing query uses
fresh randomized ECDSA coins for its requested honest handle. -/
noncomputable def answer (keys : Fin honest → EnrollmentSecret) : QueryImpl (Ports honest) (OracleComp Raw)
  | .inl (.inl n) => Raw.query (.inl n)
  | .inl (.inr (who,msg)) => do
    let digest ← raw msg
    liftComp (Signing.randomizedSign p256XModOrder p256Generator (keys who).val
      (InnerDigestSigning.p256Representative digest)) Raw
  | .inr msg => raw msg

noncomputable def step (keys : Fin honest → EnrollmentSecret) :
    QueryImpl (Ports honest) (StateT (Logs honest) (OracleComp Raw)) :=
  fun q logs => (fun r => (r, updated logs q r)) <$> answer keys q

private theorem step_run (keys : Fin honest → EnrollmentSecret) (q : (Ports honest).Domain) (logs : Logs honest) :
    (step keys q).run logs = (fun r => (r, updated logs q r)) <$> answer keys q := rfl

noncomputable def run (keys : Fin honest → EnrollmentSecret) (P : OracleComp (Ports honest) A)
    (logs : Logs honest) : OracleComp Raw (A × Logs honest) :=
  (simulateQ (step keys) P).run logs

theorem run_bind (keys : Fin honest → EnrollmentSecret) (P : OracleComp (Ports honest) A)
    (next : A → OracleComp (Ports honest) B) (logs : Logs honest) :
    run keys (P >>= next) logs = (run keys P logs >>= fun z => run keys (next z.1) z.2) := by
  simp only [run, simulateQ_bind, StateT.run_bind]

/-- The client forwards every physical call and builds a private log copy from
the query and visible reply. A refusal contributes no successful signature. -/
def copyStep : QueryImpl (Ports honest) (StateT (Logs honest) (OracleComp (Ports honest))) :=
  fun q logs => (fun r => (r, updated logs q r)) <$> ((Ports honest).query q : OracleComp (Ports honest) _)

private theorem copyStep_run (q : (Ports honest).Domain) (logs : Logs honest) :
    (copyStep q).run logs = (fun r => (r, updated logs q r)) <$> ((Ports honest).query q : OracleComp (Ports honest) _) := rfl

def copyRun (P : OracleComp (Ports honest) A) (logs : Logs honest) : OracleComp (Ports honest) (A × Logs honest) :=
  (simulateQ copyStep P).run logs

/-- Equality as an open public SHA program: the client's copy is exactly the
challenger history at every honest key, jointly with the produced result. -/
theorem copyRun_exact (keys : Fin honest → EnrollmentSecret) (P : OracleComp (Ports honest) A)
    (logs : Logs honest) :
    run keys (copyRun P logs) logs = (fun z => ((z.1,z.2),z.2)) <$> run keys P logs := by
  induction P using OracleComp.inductionOn generalizing logs with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [copyRun, run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      copyStep_run, step_run, bind_map_left, map_bind] at ih ⊢
    exact bind_congr fun r => ih r (updated logs q r)

/-- Copying replies adds no queries to any counted subset of the native ports. -/
theorem copyRun_budget (P : OracleComp (Ports honest) A) (logs : Logs honest)
    (cost : (Ports honest).Domain → Bool) (n : Nat)
    (budget : IsQueryBoundP P (fun q => cost q = true) n) :
    IsQueryBoundP (copyRun P logs) (fun q => cost q = true) n := by
  refine IsQueryBoundP.simulateQ_run_StateT_of_step budget (fun q st => ?_) logs
  rw [copyStep_run, isQueryBoundP_map_iff]
  apply (isQueryBoundP_query_iff _ _ _).2
  intro counted
  simp [counted]

def walletPort : QueryImpl (Ports honest) (OracleComp (WalletClient honest))
  | .inl base => (WalletClient honest).query (.inl base)
  | .inr msg => (WalletClient honest).query (.inr (.inl (.inl msg)))

private theorem walletPort_step (keys : Fin honest → EnrollmentSecret) (q : (Ports honest).Domain)
    (logs : Logs honest) :
    (simulateQ (walletStep keys) (walletPort q)).run logs = embed ((step keys q).run logs) := by
  rcases q with (n | ⟨who,msg⟩) | msg
  · rw [step_run]
    simp [walletPort, walletStep, StateT.run_lift, answer, updated, embed, simulateQ_map]
  · rw [step_run]
    simp only [walletPort, simulateQ_spec_query, walletStep, StateT.run, Signing.DigestReplay.impl,
      answer, embed, simulateQ_bind, simulateQ_pure, raw, bind_assoc, pure_bind,
      map_eq_bind_pure_comp]
    apply bind_congr
    intro digest
    apply bind_congr
    intro reply
    rfl
  · rw [step_run]
    simp [walletPort, walletStep, StateT.run_lift, answer, updated, embed, simulateQ_map, raw]

/-- The minimal signing interface and the anonymous wallet agree on all queries
of the native game and on every per-handle log, before interpreting SHA. -/
theorem runWallet_eq_native (keys : Fin honest → EnrollmentSecret) (P : OracleComp (Ports honest) A)
    (logs : Logs honest) :
    runWallet keys (simulateQ walletPort P) logs = embed (run keys P logs) := by
  induction P using OracleComp.inductionOn generalizing logs with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [runWallet, run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
    rw [walletPort_step]
    unfold embed
    rw [simulateQ_bind]
    exact bind_congr fun z => ih z.1 z.2

structure Candidate (honest : Nat) where
  who : Fin honest
  message : ByteArray
  signature : Signing.Signature P256Scalar

/-- The client receives public points only and submits its chosen handle after
all adaptive queries. Issuance histories and signing secrets are absent. -/
abbrev Client (honest : Nat) :=
  (Fin honest → PublicKey) → OracleComp (Ports honest) (Option (Candidate honest))

def Wins (pub : Fin honest → PublicKey) (logs : Logs honest) (out : Candidate honest)
    (digest : BindingDigest) : Prop :=
  Signing.StrongWin p256XModOrder p256Generator (pub out.who).val
    (fun _ => InnerDigestSigning.p256Representative digest) (logs out.who) out.message out.signature

open Classical in
noncomputable def trial (keys : Fin honest → EnrollmentSecret) (client : Client honest) : OracleComp Raw Bool := do
  let pub := honestPublicKey ∘ keys
  let (out, logs) ← run keys (client pub) (fun _ => [])
  match out with
  | none => pure false
  | some claim =>
    let digest ← raw claim.message
    pure (decide (Wins pub logs claim digest))

/-- The challenger samples all independent nonzero ECDSA secrets, then opens one
shared SHA table to the adversary, every honest signer and the final check. -/
noncomputable def program (client : Client honest) : OracleComp Raw Bool := do
  let keys ← liftComp (sampleHonestKeys honest) Raw
  trial keys client

noncomputable def game (client : Client honest) : ProbComp Bool :=
  Signing.Table.run (fun _ => $ᵗ BindingDigest) (program client) (fun _ => none)

noncomputable def advantage (client : Client honest) : ℝ≥0∞ :=
  Pr{let won ← game client}[won = true]

end DeviceBinding.AnonymousEnrollment.MultiUser
