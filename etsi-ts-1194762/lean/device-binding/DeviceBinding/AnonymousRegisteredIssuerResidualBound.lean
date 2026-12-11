-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerSelectedEventBound
import DeviceBinding.AnonymousRegisteredAnnotatedPublicBreak

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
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
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "TraceOut" => Option ((ByteArray → BindingDigest) × (I.K × E))

/-- The output-only issuer portion of the public selected-game residual. -/
def RegisteredAnnotatedIssuerWins (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat) (check : Obs → Bool) (out : TraceOut) : Prop :=
  ∃ (H : ByteArray → BindingDigest) (k : I.K) (e : E)
    (z : PickedRows Row p limbs S T U V) (a : Obs), out = some (H,(k,e)) ∧
    pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows = some z ∧ z.original.1.parsed = some a ∧
    (let orig := byteOriginal (fun n => (encode n).val) e.original
     let f := unexplainedForgeOutput base I v p S T U V z a
     (SigEq v.core.sg (I.dom (I.pk k)) (I.sk k) f.1 f.2.1 f.2.2 ∧
        f.1 ∉ RegisteredIssuer.successfulVectors orig.registry schema orig.issued) ∨
      unexplainedKeyOutput base I v p S T U V z a = I.sk k)

/-- Each output-only issuer residual is one of the two concrete selected
issuer events on the same returned key and evidence. -/
theorem registeredAnnotatedIssuerWins_events (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat) (check : Obs → Bool) (out : TraceOut)
    (bad : RegisteredAnnotatedIssuerWins base I v schema encode p valid S T U V check out) :
    RegisteredIssuerForgeEvent base I v schema p S T U V valid check
      (Option.map Prod.snd out) ∨
    RegisteredIssuerKeyEvent base I v schema p S T U V valid check
      (Option.map Prod.snd out) := by
  obtain ⟨H,k,e,z,a,hout,picked,parsedRow,wins⟩ := bad
  subst out
  rcases wins with forge | key
  · exact Or.inl (registeredIssuerForgeEvent_of_selected base I v schema encode
      p S T U V valid check k e z a picked parsedRow forge)
  · exact Or.inr (registeredIssuerKeyEvent_of_selected base I v schema
      p S T U V valid check k e z a picked parsedRow key)

/-- The issuer portion of the output-only residual on the complete T1/T2/T3
selected-report trace is charged exactly to T4 plus T5. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_issuerWins_le_adv
    (p : Profile) (valid : base.transfer.Valid)
    (checkRun : I.PK → ByteArray → Obs → Bool) (check : Obs → Bool)
    (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source
      schema choose pre wallet encode p valid checkRun S T U V fitI)}[
      RegisteredAnnotatedIssuerWins base I v schema encode p valid S T U V check z.1] ≤
    adv (forgeExp I v.core.sg
      (registeredIssuerForger base I v parsed req source schema choose pre wallet encode
        p S T U V valid check)) +
    adv (keyExp I
      (registeredIssuerKeyer base I v parsed req source schema choose pre wallet encode
        p S T U V valid check)) := by
  let run := registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source
    schema choose pre wallet encode p valid checkRun S T U V fitI
  have split := prEvent_mono run
    (fun z => RegisteredAnnotatedIssuerWins base I v schema encode p valid S T U V check z.1)
    (fun z => RegisteredIssuerForgeEvent base I v schema p S T U V valid check
        (Option.map Prod.snd z.1) ∨
      RegisteredIssuerKeyEvent base I v schema p S T U V valid check
        (Option.map Prod.snd z.1))
    (fun z bad => registeredAnnotatedIssuerWins_events base I v schema encode p valid
      S T U V check z.1 bad)
  exact split.trans ((prEvent_or_le run _ _).trans
    (add_le_add
      (registeredEvidenceAnnotatedSelectedReportRun_forge_le_adv base I v parsed req
        source schema choose pre wallet encode p valid checkRun check S T U V fitI)
      (registeredEvidenceAnnotatedSelectedReportRun_key_le_adv base I v parsed req
        source schema choose pre wallet encode p valid checkRun check S T U V fitI)))

end DeviceBinding.AnonymousEnrollment.Search
