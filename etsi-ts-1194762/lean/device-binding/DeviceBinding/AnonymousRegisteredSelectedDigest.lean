-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredNonexceptionCase
import DeviceBinding.AnonymousSearchPickedMatched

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

/-- On one supported physical selected row, the public external table gives
exactly the selected original inner digest. -/
theorem supportedSelected_digest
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
    (present : z.shake ≠ none) (allAux : ¬z.auxMiss) :
    (fillSHA (fun q => PrefixHashRead.shaAt q reads) outside)
      (innerMessage base.pedersen VR a.output) = a.inner := by
  have checked := publicAdmission_eq base pairing bp2 keyGen key sign issuer point
    nondegenerate other plugins ok p valid
  have pass : nativeSearchCheck base I VR p (fun _ => true) tomGT tomHT valid a = true := by
    rw [checked]
    exact admit
  have result := supportedPickedMatched base I VR PT req source p ctx.issuerKey
    (encode n).val shake reads fitI outside (fun _ => true) words tab
    (wallet ctx.walletState n) family
    (message base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok)
    valid tomGT tomHT supported x c a center parsedObs pass freshT freshF freshB
  rcases result with matched | collision
  · obtain ⟨_,_,checks⟩ := matched z pickedNative present allAux
    obtain ⟨b,bbs,hb,hbb,digest,rest⟩ := checks
    exact digest
  · exact False.elim (noCollision collision)

end DeviceBinding.AnonymousEnrollment.Search.Runtime
