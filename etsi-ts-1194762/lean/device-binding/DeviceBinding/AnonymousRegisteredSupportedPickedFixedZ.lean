-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSelectedEvidence
import DeviceBinding.AnonymousRegisteredSupportedPickedCases
import DeviceBinding.AnonymousRegisteredUnexplainedBound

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

/-- Convert the fixed selected issuance certificate to a picked break on
the exact evidence original when returned recovery misses. -/
theorem pickedBreak_fixedZ_of_issuance (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat) (ctx : Ctx) (n : Nonce) (reads : List PrefixHashRead)
    (rows : List Row) (e : E) (k : K) (z : PickedRows Row p limbs S T U V)
    (original : Row) (a : Obs)
    (outside table : ByteArray → BindingDigest)
    (evidenceEq : registeredEvidence base I schema p ctx n reads rows = some e)
    (pickedNative : pickRegistered base p
      (valid.challengeMax.trans (by decide : 128 ≤ 256))
      (nativeSearchCheck base I VR p (fun _ => true) tomGT tomHT valid)
      S T U V rows = some z)
    (old : z.original = original)
    (last : rows.getLast? = some original)
    (parsedObs : original.1.parsed = some a)
    (accepted : RetainedAcceptance BlsG1 L limbs)
    (cases : PickedIssuance base I VR PT p
      (oldestOriginal base I schema p ctx (encode n).val z.original)
      accepted k z a outside table tomGT tomHT valid)
    (miss : RecoveryMiss base.pedersen e.original
      ((registeredAccountabilityOutput base I VR schema (fun m => (encode m).val)
        p valid S T U V (fun _ _ => publicAdmission base pairing bp2 p valid) e).returned.map Prod.snd)) :
    PickedBreak base I VR PT schema p valid S T U V
      (byteOriginal (fun m => (encode m).val) e.original) accepted k z a
      outside table tomGT tomHT := by
  have selected := selectedPhysicalEvidence_identity base pairing bp2 keyGen key sign issuer
    point nondegenerate other plugins ok schema p valid S T U V ctx n reads encode rows e z
    original evidenceEq pickedNative old last
  obtain ⟨_,picked,_,byteEq⟩ := selected
  have ha : z.original.1.parsed = some a := by rw [old]; exact parsedObs
  have actualCases : PickedIssuance base I VR PT p
      (byteOriginal (fun m => (encode m).val) e.original)
      accepted k z a outside table tomGT tomHT valid := by
    rw [byteEq]
    exact cases
  exact pickedIssuance_recoveryMiss base I VR PT schema encode p valid S T U V
    (publicAdmission base pairing bp2 p valid) e z a k accepted outside table tomGT tomHT
    picked ha actualCases miss

/-- For one already selected physical row, the supported-family left
case and a recovery miss give the exact picked break on registered evidence. -/
theorem supportedPickedBreak_fixedZ
    (req : Profile → (I).PK → ByteArray → AnnexPresentationRequest)
    (source : Profile → (I).PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (ctx : Ctx) (n : Nonce) (reads : List PrefixHashRead)
    (outside : ByteArray → BindingDigest) (x : PartnerCoins limbs base.transfer.reps T U V)
    (words : Fin S → Prefix128) (shake : ByteArray → Prefix128) (tab : Key honest → Reply)
    (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row)
    (rows : List Row) (e : E) (k : K) (c : Center) (a : Obs)
    (z : PickedRows Row p limbs S T U V)
    (sampled : (req p ctx.issuerKey (encode n).val).nonce = (encode n).val)
    (domain : ctx.domain = issuer.domain)
    (indexes : base.layout.layout.limbsSignedIndex = schema.deviceIndex)
    (honestIssuer : issuer = (I).pk k) (prefixIssuer : ctx.issuerKey = issuer)
    (supported : family ∈ support (fixedTape.eagerTable (fun y =>
      signedPass (phaseTable (fun q => PrefixHashRead.shaAt q reads) outside words y) tab
        (simulateQ (nativeAt shake) ((phase words y.2).wallet
          (registeredRow base I VR PT req source p ctx.issuerKey (encode n).val
            (wallet ctx.walletState n)))))))
    (rowsEq : rows = evalCollect (fun j => family (x,j))
      (selectOriginal (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 [])
    (evidenceEq : registeredEvidence base I schema p ctx n reads rows = some e)
    (center : rowCenter base (family (x,.inl ())) = some c)
    (parsedObs : (family (x,.inl ())).1.parsed = some a)
    (admit : publicAdmission base pairing bp2 p valid a = true)
    (freshT : ∀ (j : Fin limbs) (t : Fin base.transfer.reps),
      PrefixHashRead.shaAt (transferAddress c.binding j t) reads = none)
    (freshF : ∀ r : Option (PARoles p), let k := r.map (scheduledRound p)
      PrefixHashRead.shaAt (firstAddress
        (fillSHA (fun q => PrefixHashRead.shaAt q reads)
          (originalPartnerTable (fun q => PrefixHashRead.shaAt q reads) outside x))
        (roleInput k c.binding) (roleDST k)) reads = none)
    (freshB : PrefixHashRead.shaAt (blockKey c.bbsSeed.val 1 bbsTag) reads = none)
    (noCollision : ¬ scheduledFieldCollision base p
      (fillSHA (fun q => PrefixHashRead.shaAt q reads)
        (originalPartnerTable (fun q => PrefixHashRead.shaAt q reads) outside x))
      c a (fun j => family (x,j)))
    (pickedNative : pickRegistered base p
      (valid.challengeMax.trans (by decide : 128 ≤ 256))
      (nativeSearchCheck base I VR p (fun _ => true) tomGT tomHT valid)
      S T U V rows = some z)
    (present : z.shake ≠ none) (allAux : ¬z.auxMiss)
    (miss : RecoveryMiss base.pedersen e.original
      ((registeredAccountabilityOutput base I VR schema (fun m => (encode m).val)
        p valid S T U V (fun _ _ => publicAdmission base pairing bp2 p valid) e).returned.map Prod.snd)) :
    ∃ accepted : RetainedAcceptance BlsG1 L limbs,
      PickedBreak base I VR PT schema p valid S T U V
        (byteOriginal (fun m => (encode m).val) e.original) accepted k z a
        (fillSHA (fun q => PrefixHashRead.shaAt q reads) outside)
        (fillSHA (fun q => PrefixHashRead.shaAt q reads)
          (originalPartnerTable (fun q => PrefixHashRead.shaAt q reads) outside x))
        tomGT tomHT := by
  subst rows
  let cache := fun q => PrefixHashRead.shaAt q reads
  let table := fillSHA cache (originalPartnerTable cache outside x)
  have checked := publicAdmission_eq base pairing bp2 keyGen key sign issuer point
    nondegenerate other plugins ok p valid
  have pass : nativeSearchCheck base I VR p (fun _ => true) tomGT tomHT valid a = true := by
    rw [checked]
    exact admit
  have left := supportedPickedIssuance_left base pairing bp2 keyGen key sign issuer point
    nondegenerate other plugins ok req source schema p valid S T U V fitI ctx
    (encode n).val reads outside x words shake tab (wallet ctx.walletState n)
    family k c a z sampled domain indexes honestIssuer prefixIssuer
    supported center parsedObs pass freshT freshF freshB noCollision
    pickedNative present allAux
  obtain ⟨old,lastZ,accepted,cases⟩ := left
  have last : (evalCollect (fun j => family (x,j))
      (selectOriginal (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 []).getLast? =
      some (family (x,.inl ())) := by
    rw [old] at lastZ
    exact lastZ
  refine ⟨accepted,?_⟩
  exact pickedBreak_fixedZ_of_issuance base pairing bp2 keyGen key sign issuer point
    nondegenerate other plugins ok schema encode p valid S T U V ctx n reads
    _ e k z (family (x,.inl ())) a
    (fillSHA cache outside) table evidenceEq pickedNative old last parsedObs
    accepted cases miss

end DeviceBinding.AnonymousEnrollment.Search.Runtime
