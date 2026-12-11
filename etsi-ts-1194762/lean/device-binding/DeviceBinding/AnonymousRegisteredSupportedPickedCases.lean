-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredFieldScheduleBridge
import DeviceBinding.AnonymousSearchRuntimeIssuance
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
set_option maxHeartbeats 1500000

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

/-- The nonexceptional actual row list excludes the scheduler collision in
 the supported physical family. -/
theorem no_scheduledFieldCollision_of_nonexception (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat) (reads : List PrefixHashRead) (H : ByteArray → BindingDigest)
    (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row)
    (x : PartnerCoins limbs base.transfer.reps T U V) (rows : List Row)
    (c : Center) (a : Obs)
    (rowsEq : rows = evalCollect (fun j => family (x,j))
      (selectOriginal (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 [])
    (center : rowCenter base (family (x,.inl ())) = some c)
    (parsedObs : (family (x,.inl ())).1.parsed = some a)
    (admit : publicAdmission base pairing bp2 p valid a = true)
    (clear : ¬ rowsSearchExceptional base p (publicAdmission base pairing bp2 p valid)
      (PrefixHashRead.shakeRootAt reads) (fun q => PrefixHashRead.shaAt q reads) H rows S T U V) :
    ¬ scheduledFieldCollision base p H c a (fun j => family (x,j)) := by
  have last : rows.getLast? = some (family (x,.inl ())) := by
    rw [rowsEq]
    exact registeredSchedule_oldest p (fun j => family (x,j)) (rowCenter base)
  have fresh := registeredNonexception_fresh base p (publicAdmission base pairing bp2 p valid)
    S T U V reads H rows (family (x,.inl ())) c a last center parsedObs admit clear
  intro collision
  apply fresh.2.2.2.2
  rw [rowsEq]
  exact scheduledFieldCollision_rows base p S T U V H
    (fun j => family (x,j)) c a center collision

end DeviceBinding.AnonymousEnrollment.Search.Runtime
