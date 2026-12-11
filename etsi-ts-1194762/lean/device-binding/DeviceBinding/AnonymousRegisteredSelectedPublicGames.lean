-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSelectedDigest
import DeviceBinding.AnonymousRegisteredUnexplainedRelationGames
import DeviceBinding.AnonymousRegisteredEvidenceIdentity
import DeviceBinding.AnonymousRegisteredPickerOldest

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

/-- The selected physical break wins one public game or a selected hash collision. -/
theorem supportedSelected_publicGames
    (req : Profile → (I).PK → ByteArray → AnnexPresentationRequest)
    (source : Profile → (I).PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (ctx : Ctx) (n : Nonce) (reads : List PrefixHashRead)
    (outside : ByteArray → BindingDigest)
    (x : PartnerCoins limbs base.transfer.reps T U V)
    (words : Fin S → Prefix128) (shake : ByteArray → Prefix128)
    (tab : Key honest → Reply)
    (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row)
    (c : Center) (a : Obs) (z : PickedRows Row p limbs S T U V)
    (supported : family ∈ support (fixedTape.eagerTable (fun y =>
      signedPass (phaseTable (fun q => PrefixHashRead.shaAt q reads) outside words y) tab
        (simulateQ (nativeAt shake) ((phase words y.2).wallet
          (registeredRow base I VR PT req source p ctx.issuerKey (encode n).val
            (wallet ctx.walletState n)))))))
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
      S T U V
      (evalCollect (fun j => family (x,j))
        (selectOriginal (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 []) = some z)
    (present : z.shake ≠ none) (allAux : ¬z.auxMiss)
    (rows : List Row) (e : E) (hist : Logs honest)
    (rowsEq : rows = evalCollect (fun j => family (x,j))
      (selectOriginal (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 [])
    (evidenceEq : registeredEvidence base I schema p ctx n reads rows = some e)
    (accepted : RetainedAcceptance BlsG1 L limbs) (k : K)
    (domain : (byteOriginal (fun m => (encode m).val) e.original).issuerDomain = (I).dom ((I).pk k))
    (domains : ∀ row ∈ (byteOriginal (fun m => (encode m).val) e.original).issued,
      row.record.domain = (byteOriginal (fun m => (encode m).val) e.original).issuerDomain)
    (bad : PickedBreak base I VR PT schema p valid S T U V
      (byteOriginal (fun m => (encode m).val) e.original) accepted k z a
      (fillSHA (fun q => PrefixHashRead.shaAt q reads) outside)
      (fillSHA (fun q => PrefixHashRead.shaAt q reads)
        (originalPartnerTable (fun q => PrefixHashRead.shaAt q reads) outside x))
      tomGT tomHT) :
    let orig := byteOriginal (fun m => (encode m).val) e.original
    let f := unexplainedForgeOutput base I VR p S T U V z a
    let pubOut := registeredRelationOutput base I VR schema p S T U V encode valid tomGT tomHT
      (publicAdmission base pairing bp2 p valid) (some e,hist)
    (SigEq (VR).core.sg ((I).dom ((I).pk k)) ((I).sk k) f.1 f.2.1 f.2.2 ∧
      f.1 ∉ RegisteredIssuer.successfulVectors orig.registry schema orig.issued) ∨
    unexplainedKeyOutput base I VR p S T U V z a = (I).sk k ∨
    IsGenRel (allGens (VR).core.sg base.pedersen) pubOut.1 ∨
    IsGenRel [tomGT,tomHT] pubOut.2.1 ∨
    IsGenRel (allGens (VR).core.sg base.pedersen) pubOut.2.2 ∨
    selectedCollision base.pedersen VR (scheduledRound p)
      (fillSHA (fun q => PrefixHashRead.shaAt q reads)
        (originalPartnerTable (fun q => PrefixHashRead.shaAt q reads) outside x))
      PT (pickedViews base p a ((z.shake.bind fun leg => leg.2.1.parsed).getD a) z) ∨
    collideAt (fillSHA (fun q => PrefixHashRead.shaAt q reads)
        (originalPartnerTable (fun q => PrefixHashRead.shaAt q reads) outside x))
      (bbsB0Address base.pedersen VR ((z.bbs.bind fun leg => leg.2.1.parsed).getD a))
      (bbsB0Address base.pedersen VR a) := by
  have digest : (fillSHA (fun q => PrefixHashRead.shaAt q reads) outside)
      (innerMessage base.pedersen VR a.output) = a.inner := by
    exact supportedSelected_digest base pairing bp2 keyGen key sign issuer point
      nondegenerate other plugins ok schema wallet encode req source p valid S T U V fitI
      ctx n reads outside x words shake tab family c a z supported center parsedObs admit
      freshT freshF freshB noCollision pickedNative present allAux
  have picked : pickRegistered base p
      (valid.challengeMax.trans (by decide : 128 ≤ 256))
      (nativeSearchCheck base I VR p (fun _ => true) tomGT tomHT valid)
      S T U V rows = some z := by
    rw [rowsEq]
    exact pickedNative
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
  exact pickedBreak_publicRelationGames base I VR schema p S T U V PT encode valid
    tomGT tomHT (publicAdmission base pairing bp2 p valid) e hist z a accepted k
    (fillSHA (fun q => PrefixHashRead.shaAt q reads) outside)
    (fillSHA (fun q => PrefixHashRead.shaAt q reads)
      (originalPartnerTable (fun q => PrefixHashRead.shaAt q reads) outside x))
    pickedEvidence parsedRow digest domain domains bad

end DeviceBinding.AnonymousEnrollment.Search.Runtime
