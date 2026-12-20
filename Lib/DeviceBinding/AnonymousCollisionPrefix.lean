-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousCollisionOriginal

/-! # The retained first pass of the anonymous experiment -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec ENNReal SharedShaXmd SharedShaReplay Socket
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (baseCost)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {honest controlled L width limbs : Nat} {G1 PK SK Nonce State A : Type}

/-- Private experiment state available after the frozen original. The issuer secret,
enrollment keys and memo stay inside the reduction. -/
structure IndexedOriginal (schema : Schema L width limbs) (SK PK Nonce State G1 : Type)
    (honest controlled : Nat) where
  original : Original schema PK Nonce G1 honest controlled
  keys : Fin honest → EnrollmentSecret
  issuerKey : SK
  walletState : State
  logicalLog : Signing.Log P256Scalar (SignRequest honest)
  memo : IndexedMemo honest

variable [SampleableType Nonce]
variable (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs) (profile : Profile)
variable (read : Mode1Reader I.PK Nonce G1 L limbs)
variable (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)


/-- Registration, issuance, nonce, first indexed wallet, verifier and retained SHA
read all execute in order on the original public ports. -/
noncomputable def prepareIndexedOriginal :
    OracleComp MixedPublicReads (Option (IndexedOriginal schema I.K I.PK Nonce State G1 honest controlled)) := do
  let secrets ← liftComp (sampleHonestKeys honest) MixedPublicReads
  let honestKeys := honestPublicKey ∘ secrets
  let controlledKeys ← chooseControlled honestKeys
  match register honestKeys controlledKeys with
  | none => pure none
  | some registry =>
    let key ← liftComp I.keyGen MixedPublicReads
    let (state, issued) ← (simulateQ (issueStep I key registry schema) (pre (I.pk key) registry.publicKey)).run []
    let nonce ← liftComp ($ᵗ Nonce) MixedPublicReads
    let (pass, logs) ← runWallet secrets (indexedTapePass (wallet state nonce)
      (Rewinding.fixedTape.empty, fun _ => none)) (fun _ => [])
    let view ← runReader (read profile (I.pk key) nonce pass.1.1)
    let accepted ← match view with
      | none => pure none
      | some observed => do
        let digest ← MixedPublicReads.query (.inl (.inr observed.target.message))
        pure (some ⟨observed, digest⟩)
    let original : Original schema I.PK Nonce G1 honest controlled :=
      ⟨registry, issued, I.pk key, I.dom (I.pk key), profile, nonce, pass.1.1, accepted, logs⟩
    pure (some ⟨original, secrets, key, state, pass.1.2, pass.2⟩)

private theorem walletPass_projection (secrets : Fin honest → EnrollmentSecret)
    (P : OracleComp (WalletClient honest) ByteArray) (logs : Logs honest) :
    (fun z => (z.1.1.1,z.2)) <$> runWallet secrets
      (indexedTapePass P (Rewinding.fixedTape.empty, fun _ => none)) logs = runWallet secrets P logs := by
  conv_rhs => rw [← indexedTapePass_originalWallet P]
  simp only [runWallet, simulateQ_map, StateT.run_map]

/-- Joint first-run projection, as an open mixed-oracle program. -/
theorem prepareIndexedOriginal_projection :
    Option.map IndexedOriginal.original <$> prepareIndexedOriginal I schema profile read chooseControlled pre wallet =
      originalRun I schema profile read chooseControlled pre wallet := by
  unfold prepareIndexedOriginal originalRun
  simp only [map_bind]
  apply bind_congr
  intro keys
  apply bind_congr
  intro controlledKeys
  cases registered : register (honestPublicKey ∘ keys) controlledKeys with
  | none => rfl
  | some registry =>
    simp only [map_bind]
    apply bind_congr
    intro key
    apply bind_congr
    rintro ⟨state, issued⟩
    apply bind_congr
    intro nonce
    rw [← walletPass_projection keys (wallet state nonce) (fun _ => []), bind_map_left]
    apply bind_congr
    rintro ⟨pass,logs⟩
    apply bind_congr
    intro view
    cases view <;> simp

private theorem registered_honest {keys : Fin honest → EnrollmentSecret}
    {controlledKeys : Fin controlled → PublicKey} {registry : Registry honest controlled}
    (h : register (honestPublicKey ∘ keys) controlledKeys = some registry) (who : Fin honest) :
    registry.publicKey (.inl who) = honestPublicKey (keys who) := by
  simp only [register] at h
  split at h
  · cases h
    rfl
  · cases h

/-- Every reachable accepting state has the exact registered honest keys and
the accepted message's value from the fixed SHA table. -/
theorem prepareIndexedOriginal_consistent (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (st : IndexedOriginal schema I.K I.PK Nonce State G1 honest controlled)
    (reachable : some st ∈ support (fixedPublic sha shake
      (prepareIndexedOriginal I schema profile read chooseControlled pre wallet)))
    (acc : RetainedAcceptance G1 L limbs) (accepted : st.original.accepted = some acc) :
    acc.digest = sha acc.view.target.message ∧
      ∀ who, st.original.registry.publicKey (.inl who) = honestPublicKey (st.keys who) := by
  simp only [prepareIndexedOriginal, fixedPublic, fixedMixedShake, simulateQ_bind, mem_support_bind_iff] at reachable
  obtain ⟨keys, _, controlledKeys, _, rest⟩ := reachable
  split at rest
  · simp at rest
  · rename_i registry registered
    simp only [simulateQ_bind, mem_support_bind_iff] at rest
    obtain ⟨key, _, ⟨state,issued⟩, _, nonce, _, ⟨pass,logs⟩, _, view, _, out⟩ := rest
    cases view with
    | none =>
      simp only [pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq] at out
      subst st
      cases accepted
    | some observed =>
      simp only [pure_bind, simulateQ_bind, simulateQ_spec_query, Signing.ReplayAuxiliary.resolve,
        Signing.Table.fixed, simulateQ_pure, support_pure, Set.mem_singleton_iff,
        Option.some.injEq] at out
      subst st
      cases accepted
      exact ⟨rfl, registered_honest registered⟩

/-- Actual frozen registration and verifier, followed by any budgeted continuation
of physical replay calls chosen using the original state, tapes and memo. -/
theorem replayAfterIndexedOriginal_collision
    (calls : IndexedOriginal schema I.K I.PK Nonce State G1 honest controlled →
      OracleComp (WalletClient honest) A)
    (s : Nat) (budget : ∀ st, IsQueryBoundP (calls st) (fun q => baseCost Sum.isRight q = true) s) :
    Pr{let out ← runMixedPublic (replaySuffixAfter
      (prepareIndexedOriginal I schema profile read chooseControlled pre wallet)
      IndexedOriginal.keys calls) (fun _ => none)}[
      RetainedReplayPoint IndexedOriginal.original out] ≤ s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) :=
  replaySuffixAfter_collision _ _ _ _ s _ budget
    (prepareIndexedOriginal_consistent I schema profile read chooseControlled pre wallet)

end DeviceBinding.AnonymousEnrollment
