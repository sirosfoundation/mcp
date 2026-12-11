-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredNonexceptionPicked
import DeviceBinding.AnonymousRegisteredPickedBreakSchedule
import DeviceBinding.AnonymousRegisteredPickedBreakReached
import DeviceBinding.AnonymousRegisteredKeyedFamilyReach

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

/-- With an admitted center and no exceptional read, one supported
physical family produces a reached picked-break event on the same evidence. -/
theorem nonexception_center_reachedBreak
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
    (out : Option E × Logs honest)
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
    (some_e : out.1 = some e) :
    ReachedPickedBreakAt base I VR PT schema encode p valid S T U V
      (publicAdmission base pairing bp2 p valid)
      (fillSHA (fun q => PrefixHashRead.shaAt q reads) outside) H tomGT tomHT out := by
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
  exact pickedBreak_schedule_reached base pairing bp2 keyGen key sign issuer point
    nondegenerate other plugins ok schema encode p valid S T U V ctx n reads family x
    rows e k z a out
    (fillSHA (fun q => PrefixHashRead.shaAt q reads) outside)
    (fillSHA (fun q => PrefixHashRead.shaAt q reads)
      (originalPartnerTable (fun q => PrefixHashRead.shaAt q reads) outside x))
    rowsEq some_e evidenceEq picked parsedObs prefixIssuer honestIssuer accepted bad

end DeviceBinding.AnonymousEnrollment.Search.Runtime
