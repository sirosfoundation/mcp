-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerKeyTrace
import DeviceBinding.AnonymousPhysicalSearchCollision
import DeviceBinding.AnonymousRegisteredPriorAddressTransport

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
open SharedShaReplay.ShakeFork
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {L limbs N honest controlled : Nat} {Nonce : Type}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (schema : Schema L base.transfer.bx limbs)
variable (p : Profile) (S T U V : Nat)
variable (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- A reached exception on the actual registered rows and pre-nonce read log.
`H` is fixed by the public SHA interpretation; it is not an existential table
chosen after seeing the output. -/
def EvidenceSearchExceptionalAt (H : ByteArray → BindingDigest)
    (out : Option E × Logs honest) : Prop :=
  ∃ e : E, out.1 = some e ∧
    rowsSearchExceptional base p check (PrefixHashRead.shakeRootAt e.preNonceReads)
      (fun k => PrefixHashRead.shaAt k e.preNonceReads) H e.rows S T U V

/-- The T1 detector is the prior-address report on the same returned rows and
the retained pre-nonce read log. -/
def EvidencePriorFlagAt (H : ByteArray → BindingDigest)
    (out : Option E × Logs honest) : Prop :=
  ∃ e : E, out.1 = some e ∧
    fixedPriorScore p limbs base.transfer.reps e.preNonceReads H
      (e.rows.getLast?.bind (fun row => row.1.forkCenter)) = true

/-- The T2 detector scans the scheduled field B0 pairs from the same rows. -/
def EvidenceFieldFlagAt (H : ByteArray → BindingDigest)
    (out : Option E × Logs honest) : Prop :=
  ∃ e : E, out.1 = some e ∧
    fieldB0Hit H (registeredFieldB0Pairs base p S T U V e.rows) = true

/-- Every fixed-SHA exceptional output is detected by the native prior or
scheduled-field report, on the very same registered evidence. -/
theorem evidenceSearchExceptionalAt_split (H : ByteArray → BindingDigest)
    (out : Option E × Logs honest)
    (exceptional : EvidenceSearchExceptionalAt base I schema p S T U V check H out) :
    EvidencePriorFlagAt base I schema p H out ∨
    EvidenceFieldFlagAt base I schema p S T U V H out := by
  obtain ⟨e,some_e,hit⟩ := exceptional
  rcases exception_prior_or_field base p check _ _ H e.rows hit with prior | field
  · obtain ⟨org,c,a,old,center,_,_,hp⟩ := prior
    left
    refine ⟨e,some_e,nativePriorPin_oldest_detected base p e.preNonceReads H e.rows org c old center ?_⟩
    simpa only [RegisteredPriorAddressPin, PrefixHashRead.bbsFirstAt] using hp
  · exact Or.inr ⟨e,some_e,field⟩

variable [SampleableType Nonce] {State : Type}
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)

/-- In each fixed interpretation of the actual registered client, the table
`H` used by the event is exactly the SHA implementation running that client.
The exception's probability is charged to its two report flags on this same
physical execution, before averaging over the lazy table and issuer key. -/
theorem registeredEvidence_fixed_exception_le_reports
    (keys : Fin honest → EnrollmentSecret) (H : ByteArray → BindingDigest) :
    let run := simulateQ (Signing.Table.fixed H) (MultiUser.run keys
      (registeredReplayClient base I v parsed req source schema choose pre
        (fun n => (encode n).val) wallet p S T U V (honestPublicKey ∘ keys)) (fun _ => []))
    Pr{let out ← run}[
      EvidenceSearchExceptionalAt base I schema p S T U V check (H ∘ replayAddress 0) out] ≤
      Pr{let out ← run}[EvidencePriorFlagAt base I schema p (H ∘ replayAddress 0) out] +
      Pr{let out ← run}[EvidenceFieldFlagAt base I schema p S T U V (H ∘ replayAddress 0) out] := by
  intro run
  exact (prEvent_mono run _ _ (fun out h =>
    evidenceSearchExceptionalAt_split base I schema p S T U V check (H ∘ replayAddress 0) out h)).trans
      (prEvent_or_le run _ _)

end DeviceBinding.AnonymousEnrollment.Search
