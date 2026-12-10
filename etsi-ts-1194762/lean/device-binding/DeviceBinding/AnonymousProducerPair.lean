-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousProducerPreparation
import DeviceBinding.AnonymousMultiUserPhysicalScan
import DeviceBinding.AnonymousMatchedReadback
import DeviceBinding.RegisteredVerifierReads

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (baseCost)

variable {honest controlled L limbs coreCount : Nat} {PK State Nonce : Type}

/-- The output type retains the registered nonce, selected input bytes, native
BBS proof and EPH proof. The typed registration only changes the request nonce. -/
abbrev SelectedOutput (base : BbsEphRequest limbs coreCount L) :=
  (nonce : ByteArray) × BbsEphOutput {base with nonce := nonce}

variable (base : BbsEphRequest limbs coreCount L) (request : Profile → PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)

/-- Re-run the actual full source on the supplied wire and use its returned
envelope in the registered credential parser. The existing native observer reads
its scalar replies, inner digest, binding root and device derivations in order. -/
noncomputable def parsedReadback (p : Profile) (pk : PK) (nonce wire : ByteArray) :
    OracleComp VerifierReads (Option (InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps)) := do
  match ← full p pk nonce wire with
  | none => pure none
  | some envelope =>
    let req := request p pk nonce
    match readRegisteredBbsEphOutput base req envelope wire with
    | none => pure none
    | some ⟨_,out⟩ =>
      registeredVerifierReads (profile := p) base.pedersen v parsed ⟨req.nonce,out⟩

/-- On the fixed replies actually used by this pass, successful native readback
is the registered observation of this very parser output. The original and
modified SHAKE tables instantiate the same lemma. -/
theorem parsedReadback_exact (p : Profile) (pk : PK) (nonce wire : ByteArray)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (envelope : Octets)
    (s : AnnexRequestRegistration base (request p pk nonce)) (out : BbsEphOutput s.native)
    (source : evalVerifierReads sha shake (full p pk nonce wire) = some envelope)
    (selected : readRegisteredBbsEphOutput base (request p pk nonce) envelope wire = some ⟨s,out⟩) :
    evalVerifierReads sha shake (parsedReadback base request full I v parsed p pk nonce wire) =
      some (fixedObservation (profile := p) base.pedersen v sha shake parsed
        ⟨(request p pk nonce).nonce,out⟩) := by
  have bindEval {A B : Type} (P : OracleComp VerifierReads A) (next : A → OracleComp VerifierReads B) :
      evalVerifierReads sha shake (P >>= next) = evalVerifierReads sha shake (next (evalVerifierReads sha shake P)) := by
    simp only [evalVerifierReads, simulateQ_bind]
    rfl
  unfold parsedReadback
  rw [bindEval, source]
  dsimp only
  rw [selected]
  exact registeredVerifierReads_eval _ _ parsed _ _ _

variable (schema : Schema L base.transfer.bx limbs) (encodeNonce : Nonce → ByteArray)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (sourceReader : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (parseTail : ByteArray → Option DeviceBindingTailBytes)

noncomputable def encodedRegisteredReader : Mode1Reader I.PK Nonce BlsG1 L limbs :=
  fun p pk n wire => registeredMode1Reader base req sourceReader p pk (encodeNonce n) wire

/-- Both observations come from the physical wire chosen by the replay, using
the same base public state. Only the selected raw SHAKE coordinate is replaced
during sibling readback. The physical signers have no role in this readback. -/
noncomputable def readPair (view : IndexedReplayView schema I.PK Nonce State BlsG1 honest controlled)
    (k : BindingDigest) (w : Prefix128) (wire : ByteArray) :
    OracleComp (WalletClient honest) (Option (PhysicalPair BlsG1 (SelectedOutput base) L limbs base.transfer.reps)) := do
  let orig := view.original
  match orig.accepted with
  | none => pure none
  | some acc =>
    let read := fun bytes => simulateQ Search.verifierPort (parsedReadback base req sourceReader I v parsed
      orig.profile orig.issuerKey (encodeNonce orig.nonce) bytes)
    match ← read orig.presentation with
    | none => pure none
    | some original =>
      match ← simulateQ (Search.shakeStep (ShakeProjection.address k) w) (read wire) with
      | none => pure none
      | some sibling => pure (some ⟨acc,original,sibling⟩)

variable [SampleableType Nonce]

/-- Every part of setup, registration, issuance, nonce draw, wallet, reader,
and bounded retries runs in this one program. The prefix mask is obtained by
recording the actual pre-nonce queries and replies. The scanner receives only
the returned physical pair; the challenge separately records all signing calls. -/
noncomputable def pairWallet (profile : Profile) (T : Nat) (pub : Fin honest → PublicKey) :
    OracleComp (WalletClient honest) (Option (PhysicalPair BlsG1 (SelectedOutput base) L limbs base.transfer.reps)) := do
  let reader := encodedRegisteredReader base I encodeNonce req sourceReader
  match ← prepareView I schema chooseControlled pre profile reader wallet pub with
  | none => pure none
  | some (view,reads) =>
    let pin := fun (_ : IndexedReplayView schema I.PK Nonce State BlsG1 honest controlled) addr =>
      (PrefixHashRead.shakeAt addr reads).isSome
    match ← Search.retainedRetries reader wallet parseTail pin T view with
    | none => pure none
    | some (k,_,word,candidate) =>
      readPair base I v parsed schema encodeNonce req sourceReader view k word candidate.1.wire

/-- Standard byte-message challenger client. One client-side SHAKE table
covers registration, issuance, the original and every additional physical call. -/
noncomputable def registeredPairProducer (profile : Profile) (T : Nat) :
    PairProducer honest BlsG1 (SelectedOutput base) L limbs base.transfer.reps :=
  fun pub => clientProgram
    (pairWallet base I v parsed schema encodeNonce req sourceReader chooseControlled pre wallet parseTail profile T pub)

end DeviceBinding.AnonymousEnrollment.MultiUser
