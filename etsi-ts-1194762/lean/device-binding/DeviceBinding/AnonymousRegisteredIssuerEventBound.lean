-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerEvidenceDistribution
import DeviceBinding.AnonymousRegisteredKeyedReportProjection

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
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps

/-- The selected T4 win predicate on actual keyed registered evidence. -/
def RegisteredIssuerForgeEvent (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool) :
    Option (I.K × E) → Prop
  | none => False
  | some (k,e) =>
    let f := registeredIssuerForgeChoice base I v schema p S T U V valid check (some e)
    SigEq v.core.sg (I.dom (I.pk k)) (I.sk k) f.1 f.2.1 f.2.2 ∧
      f.1 ∉ RegisteredIssuer.successfulVectors e.original.registry schema e.original.issued

/-- The selected T5 win predicate on actual keyed registered evidence. -/
def RegisteredIssuerKeyEvent (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool) :
    Option (I.K × E) → Prop
  | none => False
  | some (k,e) =>
    registeredIssuerKeyChoice base I v schema p S T U V valid check (some e) = I.sk k

/-- T4's actual keyed-evidence event is bounded by the concrete BBS forgery
game, with issuer history identified from the same reached original. -/
theorem registeredIssuerForgeEvent_le_adv (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool) :
    Pr{let out ← (registeredEvidenceKeyedRun base I v parsed req source schema choose pre
      wallet encode p S T U V)}[
      RegisteredIssuerForgeEvent base I v schema p S T U V valid check out] ≤
    adv (forgeExp I v.core.sg
      (registeredIssuerForger base I v parsed req source schema choose pre wallet encode
        p S T U V valid check)) := by
  let trace := registeredIssuerGameTrace base I v parsed req source schema choose pre
    wallet encode p S T U V
  have law := (registeredEvidenceKeyedRun_gameTrace base I v parsed req source schema
    choose pre wallet encode p S T U V).prEvent_eq
    (RegisteredIssuerForgeEvent base I v schema p S T U V valid check)
  rw [prEvent_map] at law
  rw [law, registeredIssuerForger_advantage base I v parsed req source schema choose pre
    wallet encode p S T U V valid check]
  exact prEvent_mono_of_support trace _ _ (fun t seen bad => by
    cases h : t.2.1 with
    | none => simp [RegisteredIssuerForgeEvent,h] at bad
    | some e =>
      have hist := registeredIssuerGameTrace_history base I v parsed req source schema
        choose pre wallet encode p S T U V t seen e h
      simpa [RegisteredIssuerForgeEvent,h,hist] using bad)

/-- T5's actual keyed-evidence event is bounded by the concrete BBS key game. -/
theorem registeredIssuerKeyEvent_le_adv (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool) :
    Pr{let out ← (registeredEvidenceKeyedRun base I v parsed req source schema choose pre
      wallet encode p S T U V)}[
      RegisteredIssuerKeyEvent base I v schema p S T U V valid check out] ≤
    adv (keyExp I
      (registeredIssuerKeyer base I v parsed req source schema choose pre wallet encode
        p S T U V valid check)) := by
  let trace := registeredIssuerGameTrace base I v parsed req source schema choose pre
    wallet encode p S T U V
  have law := (registeredEvidenceKeyedRun_gameTrace base I v parsed req source schema
    choose pre wallet encode p S T U V).prEvent_eq
    (RegisteredIssuerKeyEvent base I v schema p S T U V valid check)
  rw [prEvent_map] at law
  rw [law, registeredIssuerKeyer_advantage base I v parsed req source schema choose pre
    wallet encode p S T U V valid check]
  exact prEvent_mono_of_support trace _ _ (fun t seen bad => by
    cases h : t.2.1 with
    | none => simp [RegisteredIssuerKeyEvent,h] at bad
    | some e => simpa [RegisteredIssuerKeyEvent,h] using bad)

/-- The T4 alternative of the public selected-row split is exactly an
issuer-forgery event on that registered evidence, with the byte original. -/
theorem registeredIssuerForgeEvent_of_selected (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool)
    (k : I.K) (e : E)
    (z : PickedRows (LayoutRow base × WalletLog honest) p limbs S T U V)
    (a : Obs)
    (picked : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows = some z)
    (parsedRow : z.original.1.parsed = some a)
    (win :
      let orig := byteOriginal (fun n => (encode n).val) e.original
      let f := unexplainedForgeOutput base I v p S T U V z a
      SigEq v.core.sg (I.dom (I.pk k)) (I.sk k) f.1 f.2.1 f.2.2 ∧
        f.1 ∉ RegisteredIssuer.successfulVectors orig.registry schema orig.issued) :
    RegisteredIssuerForgeEvent base I v schema p S T U V valid check (some (k,e)) := by
  have selected := registeredIssuerOutputs_selected base I v schema p S T U V
    valid check e z a picked parsedRow
  simpa [RegisteredIssuerForgeEvent,registeredIssuerForgeChoice,selected,byteOriginal] using win

/-- The T5 alternative of the public selected-row split is exactly a
key-exposure event on that registered evidence. -/
theorem registeredIssuerKeyEvent_of_selected (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid) (check : Obs → Bool)
    (k : I.K) (e : E)
    (z : PickedRows (LayoutRow base × WalletLog honest) p limbs S T U V)
    (a : Obs)
    (picked : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows = some z)
    (parsedRow : z.original.1.parsed = some a)
    (win : unexplainedKeyOutput base I v p S T U V z a = I.sk k) :
    RegisteredIssuerKeyEvent base I v schema p S T U V valid check (some (k,e)) := by
  have selected := registeredIssuerOutputs_selected base I v schema p S T U V
    valid check e z a picked parsedRow
  simpa [RegisteredIssuerKeyEvent,registeredIssuerKeyChoice,selected] using win


/-- Erasing T1/T2 probe flags from the keyed report recovers the actual
keyed evidence run jointly with its sampled issuer key. -/
theorem registeredEvidenceKeyedReportRun_evidence (p : Profile) (S T U V : Nat) :
    Prod.fst <$>
      registeredEvidenceKeyedReportRun base I v parsed req source schema choose pre wallet encode
        p S T U V =ᵈ
      registeredEvidenceKeyedRun base I v parsed req source schema choose pre wallet encode
        p S T U V := by
  unfold registeredEvidenceKeyedReportRun registeredEvidenceKeyedRun
  simp only [map_bind]
  apply EvalDistEq.bind_right
  intro keys
  change Prod.fst <$> (Prod.fst <$> runPublic _ (fun _ => none)) =ᵈ
    Prod.fst <$> runPublic _ (fun _ => none)
  simp only [rawRun_bind, map_bind, Functor.map_map]
  apply EvalDistEq.bind_right
  intro st
  rcases st with ⟨⟨⟨⟨prepared,reads⟩,sh⟩,logs⟩,cache⟩
  cases prepared with
  | none => simp [registeredEvidenceKeyedReportAfter, registeredEvidenceAfterKeyed,
      Signing.Table.run,runPublic]
  | some item =>
    rcases item with ⟨⟨k,ctx⟩,n⟩
    have erase := (registeredSearchReport_rows base
      (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
        (wallet ctx.walletState n) S T U V sh logs)
      p S T U V reads cache).map
      (fun rows => (registeredEvidence base I schema p ctx n reads rows).map (Prod.mk k))
    simpa only [registeredEvidenceKeyedReportAfter, registeredEvidenceAfterKeyed,
      Signing.Table.run,runPublic,simulateQ_map,StateT.run_map,
      Functor.map_map,Function.comp_def] using erase


/-- Erasing the sampled public H and T1/T2 probe flags from the same
annotated report run yields the actual keyed registered evidence. -/
theorem registeredEvidenceAnnotatedReportRun_keyedEvidence
    (p : Profile) (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536) :
    (fun z => Option.map Prod.snd z.1) <$>
      registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode
        p S T U V fitI =ᵈ
      registeredEvidenceKeyedRun base I v parsed req source schema choose pre wallet encode
        p S T U V := by
  have trace := (registeredEvidenceAnnotatedReportRun_project base I v parsed req source
    schema choose pre wallet encode p S T U V fitI).map Prod.fst
  have keyed := registeredEvidenceKeyedReportRun_evidence base I v parsed req source schema
    choose pre wallet encode p S T U V
  simpa only [Functor.map_map,Function.comp_def] using trace.trans keyed

/-- The selected T4 predicate on the sampled-H report trace has the
concrete BBS forgeExp advantage as an upper bound. -/
theorem registeredEvidenceAnnotatedReportRun_forge_le_adv
    (p : Profile) (S T U V : Nat) (valid : base.transfer.Valid)
    (check : Obs → Bool) (fitI : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← (registeredEvidenceAnnotatedReportRun base I v parsed req source
      schema choose pre wallet encode p S T U V fitI)}[
      RegisteredIssuerForgeEvent base I v schema p S T U V valid check
        (Option.map Prod.snd z.1)] ≤
    adv (forgeExp I v.core.sg
      (registeredIssuerForger base I v parsed req source schema choose pre wallet encode
        p S T U V valid check)) := by
  have law := (registeredEvidenceAnnotatedReportRun_keyedEvidence base I v parsed req source
    schema choose pre wallet encode p S T U V fitI).prEvent_eq
    (RegisteredIssuerForgeEvent base I v schema p S T U V valid check)
  rw [prEvent_map] at law
  rw [law]
  exact registeredIssuerForgeEvent_le_adv base I v parsed req source schema choose pre wallet
    encode p S T U V valid check

/-- The selected T5 predicate on the sampled-H report trace has the
concrete BBS keyExp advantage as an upper bound. -/
theorem registeredEvidenceAnnotatedReportRun_key_le_adv
    (p : Profile) (S T U V : Nat) (valid : base.transfer.Valid)
    (check : Obs → Bool) (fitI : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← (registeredEvidenceAnnotatedReportRun base I v parsed req source
      schema choose pre wallet encode p S T U V fitI)}[
      RegisteredIssuerKeyEvent base I v schema p S T U V valid check
        (Option.map Prod.snd z.1)] ≤
    adv (keyExp I
      (registeredIssuerKeyer base I v parsed req source schema choose pre wallet encode
        p S T U V valid check)) := by
  have law := (registeredEvidenceAnnotatedReportRun_keyedEvidence base I v parsed req source
    schema choose pre wallet encode p S T U V fitI).prEvent_eq
    (RegisteredIssuerKeyEvent base I v schema p S T U V valid check)
  rw [prEvent_map] at law
  rw [law]
  exact registeredIssuerKeyEvent_le_adv base I v parsed req source schema choose pre wallet
    encode p S T U V valid check


end DeviceBinding.AnonymousEnrollment.Search
