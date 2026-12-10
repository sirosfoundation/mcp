-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchCoupling
import DeviceBinding.AnonymousCollisionRetries

/-! The frozen first pass and the counted wallet/reader pass initialize the
same private memo for subsequent retries. All output and log projections
here are simultaneous equalities before physical signing is interpreted. -/
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Rewinding
open SharedShaReplay.AuxiliaryCommon Signing.ReplayAuxiliary

variable {honest L limbs : Nat} {A B PK Nonce G1 : Type}

private theorem resolvedVerifier (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (R : OracleComp VerifierReads A) :
    simulateQ (resolve (answersAt sha shake)) (simulateQ (verifierPort (honest := honest)) R) =
      pure (evalVerifierReads sha shake R) := by
  induction R using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    cases t with
    | inl k => simpa [evalVerifierReads, verifierPort, resolve, answersAt] using ih (sha k)
    | inr k => simpa [evalVerifierReads, verifierPort, resolve, answersAt] using ih (shake k)

private theorem openPass_map (answers : PublicAnswers) (P : OracleComp (WalletClient honest) A)
    (f : A → B) :
    openPass answers (f <$> P) = (fun z => (f z.1,z.2)) <$> openPass answers P := by
  simp only [openPass, simulateQ_map, StateT.run_map, Functor.map_map]

private theorem forward_map (P : OracleComp (IndexedReplies honest) A) (f : A → B) (memo : IndexedMemo honest) :
    Signing.forwardTapePass (f <$> P) memo =
      (fun z => (f z.1,z.2)) <$> Signing.forwardTapePass P memo := by
  have tape : (Signing.fixedTapePass (f <$> P)).run memo.1 =
      (fun z => (f z.1,z.2)) <$> (Signing.fixedTapePass P).run memo.1 := by
    change (fun z => (z.1,z.2.1)) <$> (simulateQ Signing.fixedTapePassImpl (f <$> P)).run (memo.1,fixedTape.begin) =
      (fun z => (f z.1,z.2)) <$> ((fun z => (z.1,z.2.1)) <$> (simulateQ Signing.fixedTapePassImpl P).run (memo.1,fixedTape.begin))
    simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  simp only [Signing.forwardTapePass, tape, simulateQ_map, StateT.run_map, Functor.map_map]

theorem indexedTapePass_verifier (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp (WalletClient honest) A) (read : A → OracleComp VerifierReads B) (memo : IndexedMemo honest) :
    simulateQ (resolve (answersAt sha shake)) (indexedTapePass (P >>= fun a => simulateQ verifierPort (read a)) memo) =
      (fun z => ((evalVerifierReads sha shake (read z.1.1), z.1.2),z.2)) <$>
        simulateQ (resolve (answersAt sha shake)) (indexedTapePass P memo) := by
  rw [indexedTapePass_fixed, indexedTapePass_fixed]
  have resolved : openPass (answersAt sha shake) (P >>= fun a => simulateQ verifierPort (read a)) =
      openPass (answersAt sha shake) ((fun a => evalVerifierReads sha shake (read a)) <$> P) := by
    simp only [openPass, simulateQ_bind, resolvedVerifier, simulateQ_map, bind_pure_comp]
  rw [resolved, openPass_map, forward_map]

def rootedRead (read : Mode1Reader PK Nonce G1 L limbs) (profile : Profile) (pk : PK) (nonce : Nonce)
    (parseTail : ByteArray → Option DeviceBindingTailBytes) (wire : ByteArray) :
    OracleComp VerifierReads (RootedObservation G1 L limbs) := do
  let obs ← observationRead read profile pk nonce wire
  Prod.mk obs <$> bindingRootRead parseTail obs

/-- Attaching the byte reader, accepted-message digest, and binding root does
not change the first wallet's private tape, indexed logical log or signing
cache. They initialize all subsequent physical passes exactly as in the
frozen prefix, including when the byte reader queried SHAKE. -/
theorem rootedWallet_sameMemo (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp (WalletClient honest) ByteArray) (read : Mode1Reader PK Nonce G1 L limbs)
    (profile : Profile) (pk : PK) (nonce : Nonce) (parseTail : ByteArray → Option DeviceBindingTailBytes)
    (memo : IndexedMemo honest) :
    simulateQ (resolve (answersAt sha shake))
      (indexedTapePass (rootedWallet (observedWallet P read profile pk nonce) parseTail) memo) =
      (fun z => ((evalVerifierReads sha shake (rootedRead read profile pk nonce parseTail z.1.1), z.1.2), z.2)) <$>
        simulateQ (resolve (answersAt sha shake)) (indexedTapePass P memo) := by
  have prog : rootedWallet (observedWallet P read profile pk nonce) parseTail =
      P >>= fun wire => simulateQ verifierPort (rootedRead read profile pk nonce parseTail wire) := by
    simp only [rootedWallet, observedWallet, rootedRead, bind_assoc, simulateQ_bind, simulateQ_map]
  rw [prog, indexedTapePass_verifier]

end DeviceBinding.AnonymousEnrollment.Search
