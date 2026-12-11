-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerSelectedEventBound
import DeviceBinding.AnonymousRegisteredUnexplainedRelationGames

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning
open SharedShaReplay.AuxiliaryCommon
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option quotPrecheck false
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
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

noncomputable def registeredRelationEvidenceOutput (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (GT HT : TomPoint) (check : Obs → Bool)
    (e : Option E) : List BLSScalar × List TomScalar × List BLSScalar :=
  match e with
  | none => ([],[],[])
  | some e => unexplainedRelationOutputs base I v schema p S T U V encode valid GT HT check e

theorem registeredRelationOutput_eqEvidence (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (GT HT : TomPoint) (check : Obs → Bool)
    (out : Option E × Logs honest) :
    registeredRelationOutput base I v schema p S T U V encode valid GT HT check out =
      registeredRelationEvidenceOutput base I v schema encode p S T U V valid GT HT check out.1 := by
  cases out with
  | mk oe logs => cases oe <;> rfl

theorem registeredEvidenceAnnotatedSelectedReportRun_evidence
    (p : Profile) (valid : base.transfer.Valid)
    (checkRun : I.PK → ByteArray → Obs → Bool) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    (fun z => Option.map (fun x => x.2.2) z.1) <$>
      registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source schema choose
        pre wallet encode p valid checkRun S T U V fitI =ᵈ
      Prod.fst <$> registeredEvidenceRun base I v parsed req source schema choose pre wallet encode
        p S T U V := by
  have h := (registeredEvidenceAnnotatedSelectedReportRun_keyedEvidence base I v parsed
    req source schema choose pre wallet encode p valid checkRun S T U V fitI).map
      (Option.map Prod.snd)
  rw [← registeredEvidenceKeyedRun_project base I v parsed req source schema choose
    pre wallet encode p S T U V]
  simpa only [Functor.map_map, Function.comp_def, Option.map_map] using h

theorem registeredEvidenceAnnotatedSelectedReportRun_gen_le_adv
    (p : Profile) (S T U V : Nat) (valid : base.transfer.Valid)
    (GT HT : TomPoint) (check : Obs → Bool)
    (checkRun : I.PK → ByteArray → Obs → Bool)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source
      schema choose pre wallet encode p valid checkRun S T U V fitI)}[
      IsGenRel (allGens v.core.sg base.pedersen)
        (registeredRelationEvidenceOutput base I v schema encode p S T U V valid GT HT check
          (Option.map (fun x => x.2.2) z.1)).1] ≤
    adv (relExp (allGens v.core.sg base.pedersen)
      (registeredGenRelater base I v schema p S T U V parsed req source choose pre wallet encode
        valid GT HT check)) := by
  have law := (registeredEvidenceAnnotatedSelectedReportRun_evidence base I v parsed req
    source schema choose pre wallet encode p valid checkRun S T U V fitI).prEvent_eq
    (fun e => IsGenRel (allGens v.core.sg base.pedersen)
      (registeredRelationEvidenceOutput base I v schema encode p S T U V valid GT HT check e).1)
  rw [prEvent_map] at law
  rw [law, registeredGenRelater_advantage]
  rw [prEvent_map]
  apply le_of_eq
  apply prEvent_congr
  intro out
  rw [registeredRelationOutput_eqEvidence]

theorem registeredEvidenceAnnotatedSelectedReportRun_tom_le_adv
    (p : Profile) (S T U V : Nat) (valid : base.transfer.Valid)
    (GT HT : TomPoint) (check : Obs → Bool)
    (checkRun : I.PK → ByteArray → Obs → Bool)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source
      schema choose pre wallet encode p valid checkRun S T U V fitI)}[
      IsGenRel [GT,HT]
        (registeredRelationEvidenceOutput base I v schema encode p S T U V valid GT HT check
          (Option.map (fun x => x.2.2) z.1)).2.1] ≤
    adv (relExp [GT,HT]
      (registeredTomRelater base I v schema p S T U V parsed req source choose pre wallet encode
        valid GT HT check)) := by
  have law := (registeredEvidenceAnnotatedSelectedReportRun_evidence base I v parsed req
    source schema choose pre wallet encode p valid checkRun S T U V fitI).prEvent_eq
    (fun e => IsGenRel [GT,HT]
      (registeredRelationEvidenceOutput base I v schema encode p S T U V valid GT HT check e).2.1)
  rw [prEvent_map] at law
  rw [law, registeredTomRelater_advantage, prEvent_map]
  apply le_of_eq
  apply prEvent_congr
  intro out
  rw [registeredRelationOutput_eqEvidence]

theorem registeredEvidenceAnnotatedSelectedReportRun_pedersen_le_adv
    (p : Profile) (S T U V : Nat) (valid : base.transfer.Valid)
    (GT HT : TomPoint) (check : Obs → Bool)
    (checkRun : I.PK → ByteArray → Obs → Bool)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source
      schema choose pre wallet encode p valid checkRun S T U V fitI)}[
      IsGenRel (allGens v.core.sg base.pedersen)
        (registeredRelationEvidenceOutput base I v schema encode p S T U V valid GT HT check
          (Option.map (fun x => x.2.2) z.1)).2.2] ≤
    adv (relExp (allGens v.core.sg base.pedersen)
      (registeredPedersenRelater base I v schema p S T U V parsed req source choose pre wallet encode
        valid GT HT check)) := by
  have law := (registeredEvidenceAnnotatedSelectedReportRun_evidence base I v parsed req
    source schema choose pre wallet encode p valid checkRun S T U V fitI).prEvent_eq
    (fun e => IsGenRel (allGens v.core.sg base.pedersen)
      (registeredRelationEvidenceOutput base I v schema encode p S T U V valid GT HT check e).2.2)
  rw [prEvent_map] at law
  rw [law, registeredPedersenRelater_advantage, prEvent_map]
  apply le_of_eq
  apply prEvent_congr
  intro out
  rw [registeredRelationOutput_eqEvidence]

end DeviceBinding.AnonymousEnrollment.Search
