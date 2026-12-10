-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousProducerPair
import DeviceBinding.AnonymousSearchCoupling

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon Signing.ReplayAuxiliary

variable {honest controlled L limbs coreCount : Nat} {State Nonce A : Type}

private theorem resolveReader (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (R : OracleComp VerifierReads A) :
    simulateQ (resolve (Search.answersAt sha shake)) (simulateQ (Search.verifierPort (honest := honest)) R) =
      pure (evalVerifierReads sha shake R) := by
  induction R using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    cases q with
    | inl k => simpa [evalVerifierReads, Search.verifierPort, resolve, Search.answersAt] using ih (sha k)
    | inr k => simpa [evalVerifierReads, Search.verifierPort, resolve, Search.answersAt] using ih (shake k)

variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v) (sch : Schema L base.transfer.bx limbs)
variable (encodeNonce : Nonce → ByteArray) (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))

/-- The selected source, request registration and per-wire parser in native
readback succeed exactly when the registered Mode 1 reader accepted that wire.
The native observation is then read from the same verifier tables. -/
theorem parsedReadback_isSome (p : Profile) (pk : I.PK) (nonce wire : ByteArray)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    (evalVerifierReads sha shake (parsedReadback base req full I v parsed p pk nonce wire)).isSome =
      (evalVerifierReads sha shake (registeredMode1Reader base req full p pk nonce wire)).isSome := by
  let payload := evalVerifierReads sha shake (full p pk nonce wire)
  let pick := readRegisteredBbsEphOutput base (req p pk nonce)
  have read : (evalVerifierReads sha shake (registeredMode1Reader base req full p pk nonce wire)).isSome =
      (payload.bind (fun e => pick e wire)).isSome := by
    unfold registeredMode1Reader evalVerifierReads
    rw [simulateQ_map]
    change (Option.bind payload (fun e => Option.bind (pick e wire) _)).isSome = _
    cases payload with
    | none => rfl
    | some e =>
      dsimp only [Option.bind]
      cases pick e wire with
      | none => rfl
      | some sel => cases sel; rfl
  rw [read]
  have step {C D : Type} (P : OracleComp VerifierReads C) (next : C → OracleComp VerifierReads D) :
      evalVerifierReads sha shake (P >>= next) = evalVerifierReads sha shake (next (evalVerifierReads sha shake P)) := by
    simp only [evalVerifierReads,simulateQ_bind]
    rfl
  unfold parsedReadback
  rw [step]
  cases h : payload with
  | none =>
    dsimp only [payload] at h
    rw [h]
    rfl
  | some e =>
    dsimp only [payload] at h
    rw [h]
    dsimp only [Option.bind]
    cases q : pick e wire with
    | none =>
      dsimp only [pick] at q
      simp only [q]
      rfl
    | some sel =>
      obtain ⟨registration,out⟩ := sel
      dsimp only [pick] at q
      simp only [q,registeredVerifierReads_eval]
      rfl

/-- The selected pass and unchanged original are read back on the actual
tables of their respective verifier runs, with the original accepted fields
and every per-key physical log preserved jointly. -/
theorem readPair_fixed (view : IndexedReplayView sch I.PK Nonce State BlsG1 honest controlled)
    (k : BindingDigest) (word : Prefix128) (wire : ByteArray)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (keys : Fin honest → EnrollmentSecret) (logs : Logs honest) :
    let read := parsedReadback base req full I v parsed view.original.profile view.original.issuerKey
      (encodeNonce view.original.nonce)
    let pair := do
      let acc ← view.original.accepted
      let original ← evalVerifierReads sha shake (read view.original.presentation)
      let sibling ← evalVerifierReads sha (Function.update shake (ShakeProjection.address k) word) (read wire)
      pure (PhysicalPair.mk acc original sibling)
    fixedPublic sha shake
      (runWallet keys (readPair base I v parsed sch encodeNonce req full view k word wire) logs) =
      pure (pair,logs) := by
  intro read pair
  rw [Search.runWallet_fixed]
  unfold readPair pair
  dsimp only
  cases h : view.original.accepted with
  | none => rfl
  | some acc =>
    simp only [simulateQ_bind, resolveReader, pure_bind]
    cases a : evalVerifierReads sha shake (read view.original.presentation) with
    | none => rfl
    | some original =>
      simp only [read] at a
      simp only [Search.resolve_shakeStep, resolveReader, pure_bind, simulateQ_bind]
      cases b : evalVerifierReads sha (Function.update shake (ShakeProjection.address k) word) (read wire) <;> rfl

end DeviceBinding.AnonymousEnrollment.MultiUser
