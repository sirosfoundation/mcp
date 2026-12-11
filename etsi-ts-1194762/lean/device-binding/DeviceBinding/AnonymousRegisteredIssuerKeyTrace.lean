-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousProducerPreparation
import DeviceBinding.AnonymousRegisteredEvidenceLaw

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket
open SharedShaReplay.AuxiliaryCommon
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {honest controlled L width limbs : Nat} {G1 State : Type}
variable (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)

/-- Retain the issuer key sampled after successful registration, without
changing the public prefix or its issuance calls. An aborted registration
returns `none` and never samples an issuer key. -/
noncomputable def publicPrefixKeyed (pub : Fin honest → PublicKey) :
    OracleComp MixedPublicReads
      (Option (I.K × PublicPrefix schema I.PK G1 State honest controlled)) := do
  let controlledKeys ← choose pub
  match register pub controlledKeys with
  | none => pure none
  | some registry =>
    let k ← liftComp I.keyGen MixedPublicReads
    let (state, issued) ← (simulateQ (issueStep I k registry schema)
      (pre (I.pk k) registry.publicKey)).run []
    pure (some (k, ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩))

/-- Erasing the retained issuer key recovers exactly the old public prefix,
including the registration-abort and physical issuance behavior. -/
theorem publicPrefixKeyed_project (pub : Fin honest → PublicKey) :
    (Option.map Prod.snd) <$> publicPrefixKeyed I schema choose pre pub =
      publicPrefix I schema choose pre pub := by
  unfold publicPrefixKeyed publicPrefix
  simp only [map_bind]
  apply bind_congr
  intro controlledKeys
  cases h : register pub controlledKeys with
  | none => rfl
  | some registry =>
    simp only [map_bind]
    apply bind_congr
    intro k
    apply bind_congr
    intro result
    rfl

/-- Any reached keyed prefix carries precisely the sampled key's public
issuer value. This is the pointwise T0 provenance invariant. -/
theorem publicPrefixKeyed_issuer (pub : Fin honest → PublicKey)
    (out : Option (I.K × PublicPrefix schema I.PK G1 State honest controlled))
    (seen : out ∈ support (publicPrefixKeyed I schema choose pre pub))
    (k : I.K) (ctx : PublicPrefix schema I.PK G1 State honest controlled)
    (selected : out = some (k,ctx)) : ctx.issuerKey = I.pk k := by
  unfold publicPrefixKeyed at seen
  rw [mem_support_bind_iff] at seen
  obtain ⟨controlledKeys,_,seen⟩ := seen
  cases h : register pub controlledKeys with
  | none =>
    simp only [h, support_pure, Set.mem_singleton_iff] at seen
    rw [selected] at seen
    cases seen
  | some registry =>
    simp only [h, mem_support_bind_iff] at seen
    obtain ⟨key,_,step,_,done⟩ := seen
    simp only [support_pure, Set.mem_singleton_iff] at done
    rw [selected] at done
    injection done with pair
    obtain ⟨rfl,rfl⟩ := pair
    rfl

end DeviceBinding.AnonymousEnrollment.MultiUser

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning

variable {honest controlled limbs N L : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)

/-- Projecting the original from the actual registered evidence run is
distributionally identical to the already frozen original experiment. This
keeps aborts, issuer issuance, the original signing log, and both lazy tables. -/
theorem evidenceRun_original_law (p : Profile) (S T U V : Nat) :
    (fun z => z.1.map RegisteredEvidence.original) <$>
      registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V =ᵈ
      runOriginal I schema p
        (encodedRegisteredReader base I (fun n => (encode n).val) req source) choose pre wallet := by
  simpa only [registeredEvidenceRun, map_bind, Signing.Table.run,
    simulateQ_map, StateT.run_map, Functor.map_map] using
    (registeredReplayClient_original base I v parsed req source schema choose pre wallet
      (fun n => (encode n).val) p S T U V)

/-- A configured-verifier mismatch on the actual original experiment is
charged only to the independently sampled issuer key. -/
theorem runOriginal_issuerMismatch_le (issuer : I.PK) (p : Profile) :
    Pr{let out ← (runOriginal I schema p
      (encodedRegisteredReader base I (fun n => (encode n).val) req source) choose pre wallet)}[
      ∃ orig, out = some orig ∧ orig.issuerKey ≠ issuer] ≤
      Pr{let k ← I.keyGen}[I.pk k ≠ issuer] := by
  apply runMixedPublic_le_of_fixedPublic
  intro sha shake
  unfold originalRun
  simp only [fixedPublic_bind, fixedPublic_coins]
  apply prEvent_bind_le_of_forall_le
  intro keys
  apply prEvent_bind_le_of_forall_le
  intro controlledKeys
  cases h : register (honestPublicKey ∘ keys) controlledKeys with
  | none => simp [fixedPublic, fixedMixedShake]
  | some registry =>
    simp only [fixedPublic_bind, fixedPublic_coins]
    apply (prEvent_bind_le_prEvent_of_support I.keyGen _
      (fun k => I.pk k ≠ issuer) _ ?_)
    intro key _ good
    apply prEvent_eq_zero_of_forall_mem_support
    intro out reached bad
    simp at reached
    obtain ⟨state,issued,_,nonce,wire,logs,_,view,_,last⟩ := reached
    cases view with
    | none => simp_all [fixedPublic, fixedMixedShake]
    | some observed =>
      simp_all [fixedPublic, fixedMixedShake]
      obtain ⟨digest,_,eq⟩ := last
      subst out
      obtain ⟨orig,hOrig,mismatch⟩ := bad
      cases hOrig
      exact mismatch rfl

/-- T0 is an event on the actual registered evidence output. The original
projection law charges it to the issuer key draw, including all aborts and
the complete physical replay suffix. -/
def EvidenceIssuerMismatch (issuer : I.PK)
    (out : Option (RegisteredEvidence schema base I.PK Nonce honest controlled) × Logs honest) : Prop :=
  ∃ orig, out.1.map RegisteredEvidence.original = some orig ∧ orig.issuerKey ≠ issuer

theorem evidenceRun_issuerMismatch_le (issuer : I.PK) (p : Profile) (S T U V : Nat) :
    Pr{let out ← registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V}[
      EvidenceIssuerMismatch base I schema issuer out] ≤
      Pr{let k ← I.keyGen}[I.pk k ≠ issuer] := by
  have law := (evidenceRun_original_law base I v parsed req source schema choose pre wallet encode p S T U V).prEvent_eq
    (fun z => ∃ orig, z = some orig ∧ orig.issuerKey ≠ issuer)
  rw [prEvent_map] at law
  exact law.le.trans (runOriginal_issuerMismatch_le base I req source schema choose pre wallet encode issuer p)

end DeviceBinding.AnonymousEnrollment.Search
