-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredObservedPublicGames
import DeviceBinding.AnonymousRegisteredNonexceptionPublicBreak
import DeviceBinding.AnonymousRegisteredEvidenceDomains

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Rewinding
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {L limbs N honest controlled : Nat} (base : BbsEphRequest limbs N L)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ a : BlsG1, pairing a bp2 = 0 → a = 0)
variable (other : Fin 2 → ScalarVerifierPort (SelectedOutput base))
variable (plugins : (i : Fin 2) → ScalarPluginPort (other i) base.pedersen)
variable (ok : SelectedOutput base → Bool)
local notation "I" => (base.issuerSetup bp2).issuerModel keyGen key sign
local notation "VR" => verifier base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "PT" => parsedTail base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
variable (req : Profile → (I).PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → (I).PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L base.transfer.bx limbs)
variable {State Nonce : Type}
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)
local notation "Ctx" => PublicPrefix schema (I).PK BlsG1 State honest controlled
local notation "Row" => LayoutRow base × WalletLog honest
local notation "E" => RegisteredEvidence schema base (I).PK Nonce honest controlled
variable [SampleableType Nonce]

/-- The selected public relation wins retain a certified sibling pair for a
sampled-H collision rather than defaulting missing observations. -/
def PublicObservedWinsAt (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (H : ByteArray → BindingDigest) (k : K) (e : E)
    (z : PickedRows Row p limbs S T U V) (a : Obs) : Prop :=
  let orig := byteOriginal (fun n => (encode n).val) e.original
  let f := unexplainedForgeOutput base I VR p S T U V z a
  let pubOut := registeredRelationOutput base I VR schema p S T U V encode valid tomGT tomHT
    (publicAdmission base pairing bp2 p valid) (some e,(fun _ => [] : Logs honest))
  (SigEq (VR).core.sg ((I).dom ((I).pk k)) ((I).sk k) f.1 f.2.1 f.2.2 ∧
    f.1 ∉ RegisteredIssuer.successfulVectors orig.registry schema orig.issued) ∨
  unexplainedKeyOutput base I VR p S T U V z a = (I).sk k ∨
  IsGenRel (allGens (VR).core.sg base.pedersen) pubOut.1 ∨
  IsGenRel [tomGT,tomHT] pubOut.2.1 ∨
  IsGenRel (allGens (VR).core.sg base.pedersen) pubOut.2.2 ∨
  ReachedSelectedHashBreakAt base I VR PT schema p valid S T U V
    (publicAdmission base pairing bp2 p valid) H (some e,(fun _ => [] : Logs honest))

/-- An output-only public event with an actual selected row and an observed
T3 witness on the same sampled table. -/
def RegisteredAnnotatedObservedBreak (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat) (out : Option ((ByteArray → BindingDigest) × (K × E))) : Prop :=
  ∃ H k e z a, out = some (H,(k,e)) ∧
    pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      (publicAdmission base pairing bp2 p valid) S T U V e.rows = some z ∧
    z.original.1.parsed = some a ∧
    PublicObservedWinsAt base pairing bp2 keyGen key sign issuer point nondegenerate
      other plugins ok schema encode p valid S T U V H k e z a

theorem nonexception_center_observedBreak
    (req : Profile → (I).PK → ByteArray → AnnexPresentationRequest)
    (source : Profile → (I).PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (ctx : Ctx) (n : Nonce) (reads : List PrefixHashRead)
    (H outside : ByteArray → BindingDigest)
    (x : PartnerCoins limbs base.transfer.reps T U V)
    (words : Fin S → Prefix128) (shake : ByteArray → Prefix128)
    (tab : Key honest → Reply)
    (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row)
    (rows : List Row) (e : E) (k : K) (c : Center) (a : Obs)
    (out : Option ((ByteArray → BindingDigest) × (K × E)))
    (sampled : (req p ctx.issuerKey (encode n).val).nonce = (encode n).val)
    (domain : ctx.domain = issuer.domain)
    (indexes : base.layout.layout.limbsSignedIndex = schema.deviceIndex)
    (honestIssuer : issuer = (I).pk k) (prefixIssuer : ctx.issuerKey = issuer)
    (supported : family ∈ support (fixedTape.eagerTable (fun y =>
      signedPass (phaseTable (fun q => PrefixHashRead.shaAt q reads) outside words y) tab
        (simulateQ (nativeAt shake) ((phase words y.2).wallet
          (registeredRow base I VR PT req source p ctx.issuerKey (encode n).val
            (wallet ctx.walletState n)))))))
    (tableEq : H = fillSHA (fun q => PrefixHashRead.shaAt q reads)
      (originalPartnerTable (fun q => PrefixHashRead.shaAt q reads) outside x))
    (rowsEq : rows = evalCollect (fun j => family (x,j))
      (selectOriginal (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 [])
    (evidenceEq : registeredEvidence base I schema p ctx n reads rows = some e)
    (center : rowCenter base (family (x,.inl ())) = some c)
    (parsedObs : (family (x,.inl ())).1.parsed = some a)
    (admit : publicAdmission base pairing bp2 p valid a = true)
    (clear : ¬ rowsSearchExceptional base p (publicAdmission base pairing bp2 p valid)
      (PrefixHashRead.shakeRootAt reads) (fun q => PrefixHashRead.shaAt q reads) H rows S T U V)
    (complete : completePartners base I schema p valid S T U V
      (publicAdmission base pairing bp2 p valid) e)
    (miss : RecoveryMiss base.pedersen e.original
      ((registeredAccountabilityOutput base I VR schema (fun m => (encode m).val)
        p valid S T U V (fun _ _ => publicAdmission base pairing bp2 p valid) e).returned.map Prod.snd))
    (keyDomain : (byteOriginal (fun m => (encode m).val) e.original).issuerDomain =
      (I).dom ((I).pk k))
    (issuedDomains : ∀ row ∈ (byteOriginal (fun m => (encode m).val) e.original).issued,
      row.record.domain = (byteOriginal (fun m => (encode m).val) e.original).issuerDomain)
    (some_e : out = some (H,(k,e))) :
    RegisteredAnnotatedObservedBreak base pairing bp2 keyGen key sign issuer point
      nondegenerate other plugins ok schema encode p valid S T U V out := by
  subst H
  obtain ⟨z,picked,present,allAux,freshT,freshF,freshB,noCollision⟩ :=
    nonexception_picked_inputs base pairing bp2 keyGen key sign issuer point
      nondegenerate other plugins ok schema p valid S T U V ctx n reads
      (fillSHA (fun q => PrefixHashRead.shaAt q reads)
        (originalPartnerTable (fun q => PrefixHashRead.shaAt q reads) outside x))
      family x rows e c a rowsEq evidenceEq center parsedObs admit clear complete
  have fixed : ∃ accepted : RetainedAcceptance BlsG1 L limbs,
      PickedBreak base I VR PT schema p valid S T U V
        (byteOriginal (fun m => (encode m).val) e.original) accepted k z a
        (fillSHA (fun q => PrefixHashRead.shaAt q reads) outside)
        (fillSHA (fun q => PrefixHashRead.shaAt q reads)
          (originalPartnerTable (fun q => PrefixHashRead.shaAt q reads) outside x))
        tomGT tomHT := by
    exact supportedPickedBreak_fixedZ base pairing bp2 keyGen key sign issuer point
      nondegenerate other plugins ok schema wallet encode req source p valid S T U V fitI
      ctx n reads outside x words shake tab family rows e k c a z sampled domain indexes
      honestIssuer prefixIssuer supported rowsEq evidenceEq center parsedObs admit
      freshT freshF freshB noCollision picked present allAux miss
  obtain ⟨accepted,bad⟩ := fixed
  have pickedNative : pickRegistered base p
      (valid.challengeMax.trans (by decide : 128 ≤ 256))
      (nativeSearchCheck base I VR p (fun _ => true) tomGT tomHT valid)
      S T U V
      (evalCollect (fun j => family (x,j))
        (selectOriginal (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 []) = some z := by
    rw [← rowsEq]
    exact picked
  have digest : (fillSHA (fun q => PrefixHashRead.shaAt q reads) outside)
      (innerMessage base.pedersen VR a.output) = a.inner := by
    exact supportedSelected_digest base pairing bp2 keyGen key sign issuer point
      nondegenerate other plugins ok schema wallet encode req source p valid S T U V fitI
      ctx n reads outside x words shake tab family c a z supported center parsedObs admit
      freshT freshF freshB noCollision pickedNative present allAux
  have eRows := registeredEvidence_some_rows base I schema p ctx n reads rows e evidenceEq
  have pickedEvidence : pickRegistered base p
      (valid.challengeMax.trans (by decide : 128 ≤ 256))
      (publicAdmission base pairing bp2 p valid) S T U V e.rows = some z := by
    rw [eRows]
    rw [← publicAdmission_eq base pairing bp2 keyGen key sign issuer point
      nondegenerate other plugins ok p valid]
    exact picked
  have last : rows.getLast? = some (family (x,.inl ())) := by
    rw [rowsEq]
    exact registeredSchedule_oldest p (fun j => family (x,j)) (rowCenter base)
  have lastZ := Search.pickRegistered_oldest base p
    (valid.challengeMax.trans (by decide : 128 ≤ 256))
    (nativeSearchCheck base I VR p (fun _ => true) tomGT tomHT valid) rows z picked
  have old : z.original = family (x,.inl ()) := Option.some.inj (lastZ.symm.trans last)
  have parsedRow : z.original.1.parsed = some a := by rw [old]; exact parsedObs
  have observed : PublicObservedWinsAt base pairing bp2 keyGen key sign issuer point
      nondegenerate other plugins ok schema encode p valid S T U V
      (fillSHA (fun q => PrefixHashRead.shaAt q reads)
        (originalPartnerTable (fun q => PrefixHashRead.shaAt q reads) outside x)) k e z a := by
    simpa only [PublicObservedWinsAt] using
      (pickedBreak_publicGames_observed base I VR PT schema encode p valid S T U V
        (publicAdmission base pairing bp2 p valid) tomGT tomHT e z a accepted k
        (fillSHA (fun q => PrefixHashRead.shaAt q reads) outside)
        (fillSHA (fun q => PrefixHashRead.shaAt q reads)
          (originalPartnerTable (fun q => PrefixHashRead.shaAt q reads) outside x))
        pickedEvidence parsedRow digest keyDomain issuedDomains bad)
  exact ⟨_,k,e,z,a,some_e,pickedEvidence,parsedRow,observed⟩

end DeviceBinding.AnonymousEnrollment.Search.Runtime
