-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredPickerOldest
import DeviceBinding.AnonymousRegisteredPickedBreakReached
import DeviceBinding.AnonymousRegisteredSupportedPickedFixedZ
import DeviceBinding.AnonymousRegisteredEvidencePrefix
import DeviceBinding.AnonymousRegisteredPickedBreakBudget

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

/-- On a physical schedule, the picked row is the oldest original;
its fixed picked break is therefore a reached event on the same output. -/
theorem pickedBreak_schedule_reached (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat) (ctx : Ctx) (n : Nonce) (reads : List PrefixHashRead)
    (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row)
    (x : PartnerCoins limbs base.transfer.reps T U V)
    (rows : List Row) (e : E) (k : K) (z : PickedRows Row p limbs S T U V)
    (a : Obs) (out : Option E × Logs honest)
    (ext table : ByteArray → BindingDigest)
    (rowsEq : rows = evalCollect (fun j => family (x,j))
      (selectOriginal (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 [])
    (some_e : out.1 = some e)
    (evidenceEq : registeredEvidence base I schema p ctx n reads rows = some e)
    (pickedNative : pickRegistered base p
      (valid.challengeMax.trans (by decide : 128 ≤ 256))
      (nativeSearchCheck base I VR p (fun _ => true) tomGT tomHT valid)
      S T U V rows = some z)
    (parsedObs : (family (x,.inl ())).1.parsed = some a)
    (prefixIssuer : ctx.issuerKey = issuer)
    (honestIssuer : issuer = (I).pk k)
    (accepted : RetainedAcceptance BlsG1 L limbs)
    (bad : PickedBreak base I VR PT schema p valid S T U V
      (byteOriginal (fun m => (encode m).val) e.original) accepted k z a
      ext table tomGT tomHT) :
    ReachedPickedBreakAt base I VR PT schema encode p valid S T U V
      (publicAdmission base pairing bp2 p valid) ext table tomGT tomHT out := by
  have last : rows.getLast? = some (family (x,.inl ())) := by
    rw [rowsEq]
    exact registeredSchedule_oldest p (fun j => family (x,j)) (rowCenter base)
  have lastZ := Search.pickRegistered_oldest base p
    (valid.challengeMax.trans (by decide : 128 ≤ 256))
    (nativeSearchCheck base I VR p (fun _ => true) tomGT tomHT valid) rows z pickedNative
  have old : z.original = family (x,.inl ()) := Option.some.inj (lastZ.symm.trans last)
  exact pickedBreak_fixedZ_reached base pairing bp2 keyGen key sign issuer point
    nondegenerate other plugins ok schema encode p valid S T U V ctx n reads rows e k z
    (family (x,.inl ())) a out ext table some_e evidenceEq pickedNative old last
    parsedObs prefixIssuer honestIssuer accepted bad

end DeviceBinding.AnonymousEnrollment.Search.Runtime
