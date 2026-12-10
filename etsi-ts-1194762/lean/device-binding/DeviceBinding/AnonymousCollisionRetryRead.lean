-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousCollisionReplay
import DeviceBinding.AnonymousSearchPass

/-! # The same verifier and digest read on each physical retry -/

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (baseCost)

variable {honest controlled L width limbs : Nat} {G1 PK Nonce State A : Type}

/-- Both the retained first pass and a replay carry the exact wire and the
reader's result, including the digest actually read on its target message. -/
structure Observation (G1 : Type) (L limbs : Nat) where
  wire : ByteArray
  accepted : Option (RetainedAcceptance G1 L limbs)

def originalObservation {schema : Schema L width limbs}
    (orig : Original schema PK Nonce G1 honest controlled) : Observation G1 L limbs :=
  ⟨orig.presentation, orig.accepted⟩

def verifierPort : QueryImpl VerifierReads (OracleComp (WalletClient honest))
  | .inl bytes => (WalletClient honest).query (.inr (.inl (.inl bytes)))
  | .inr bytes => (WalletClient honest).query (.inr (.inr bytes))

/-- The reader gets its ordinary public inputs. Only the two public hash
queries from the reader enter the wallet program. -/
def observationRead (read : Mode1Reader PK Nonce G1 L limbs)
    (profile : Profile) (pk : PK) (nonce : Nonce) (wire : ByteArray) :
    OracleComp VerifierReads (Observation G1 L limbs) := do
  match ← read profile pk nonce wire with
  | none => pure ⟨wire, none⟩
  | some view =>
    let digest ← VerifierReads.query (.inl view.target.message)
    pure ⟨wire, some ⟨view, digest⟩⟩

/-- The extra direct SHA query is exactly the one made by the frozen original
after the verifier accepts. Verifier rejection preserves the original wire. -/
theorem observationRead_frozen (read : Mode1Reader PK Nonce G1 L limbs)
    (profile : Profile) (pk : PK) (nonce : Nonce) (wire : ByteArray) :
    runReader (observationRead read profile pk nonce wire) = (do
      match ← runReader (read profile pk nonce wire) with
      | none => pure ⟨wire, none⟩
      | some view =>
        let digest ← MixedPublicReads.query (.inl (.inr view.target.message))
        pure ⟨wire, some ⟨view, digest⟩⟩) := by
  simp only [observationRead, runReader, simulateQ_bind]
  apply bind_congr
  rintro (_ | view) <;> simp only [simulateQ_pure, simulateQ_bind, simulateQ_spec_query]
  rfl

def observedWallet (P : OracleComp (WalletClient honest) ByteArray)
    (read : Mode1Reader PK Nonce G1 L limbs) (profile : Profile) (pk : PK) (nonce : Nonce) :
    OracleComp (WalletClient honest) (Observation G1 L limbs) := do
  let wire ← P
  simulateQ verifierPort (observationRead read profile pk nonce wire)

private theorem runWallet_verifier (keys : Fin honest → EnrollmentSecret) (P : OracleComp VerifierReads A)
    (logs : Logs honest) : runWallet keys (simulateQ verifierPort P) logs =
      (fun a => (a,logs)) <$> runReader P := by
  induction P using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [runWallet, runReader, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at ih ⊢
    cases q <;> simp only [verifierPort, simulateQ_spec_query, walletStep, StateT.run_lift, bind_assoc, pure_bind]
    all_goals exact bind_congr fun a => ih a

/-- An unforked observed pass, including its per-key signing logs, executes the
same wallet followed by the frozen verifier and target digest read. -/
theorem observedWallet_frozen (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (WalletClient honest) ByteArray) (logs : Logs honest)
    (read : Mode1Reader PK Nonce G1 L limbs) (profile : Profile) (pk : PK) (nonce : Nonce) :
    runWallet keys (observedWallet P read profile pk nonce) logs = (do
      let (wire, finalLogs) ← runWallet keys P logs
      let observation ← runReader (observationRead read profile pk nonce wire)
      pure (observation, finalLogs)) := by
  simp only [observedWallet, runWallet, simulateQ_bind, StateT.run_bind]
  apply bind_congr
  rintro ⟨wire, finalLogs⟩
  refine (runWallet_verifier keys (observationRead read profile pk nonce wire) finalLogs).trans ?_
  rw [map_eq_bind_pure_comp]
  rfl

/-- First-pass observation after projecting away the internal logical transcript
and memo. The same reader can therefore be placed inside the retry loop. -/
theorem observedWallet_first (P : OracleComp (WalletClient honest) ByteArray)
    (read : Mode1Reader PK Nonce G1 L limbs) (profile : Profile) (pk : PK) (nonce : Nonce) :
    (fun z => z.1.1) <$> indexedTapePass (observedWallet P read profile pk nonce)
      (Rewinding.fixedTape.empty, fun _ => none) = observedWallet P read profile pk nonce :=
  indexedTapePass_originalWallet _

theorem verifier_zero (P : OracleComp VerifierReads A) :
    IsQueryBoundP (simulateQ (verifierPort (honest := honest)) P) (fun q => baseCost Sum.isRight q = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, ← Nat.zero_add 0]
    apply isQueryBoundP_bind (m := 0) _ (fun a _ => ih a)
    cases q <;> exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [baseCost])

theorem observedWallet_signBudget (P : OracleComp (WalletClient honest) ByteArray)
    (read : Mode1Reader PK Nonce G1 L limbs) (profile : Profile) (pk : PK) (nonce : Nonce) (s : Nat)
    (budget : IsQueryBoundP P (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (observedWallet P read profile pk nonce) (fun q => baseCost Sum.isRight q = true) s := by
  exact isQueryBoundP_bind (m := 0) budget (fun _ _ => verifier_zero _)

end DeviceBinding.AnonymousEnrollment.Search
