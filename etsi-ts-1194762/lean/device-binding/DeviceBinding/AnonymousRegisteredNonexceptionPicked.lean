-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredEvidencePicker
import DeviceBinding.AnonymousRegisteredSupportedPickedCases

/-! Transport a completed evidence picker to the exact physical row list. -/
namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd MultiUser MultiUser.DigestSigning
open SharedShaReplay.AuxiliaryTrials Rewinding
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {L limbs N honest controlled : Nat} (base : BbsEphRequest limbs N L)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {K : Type} (keyGen : ProbComp K)
variable (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2))
variable (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ a : BlsG1, pairing a bp2 = 0 → a = 0)
variable (other : Fin 2 → ScalarVerifierPort (SelectedOutput base))
variable (plugins : (i : Fin 2) → ScalarPluginPort (other i) base.pedersen)
variable (ok : SelectedOutput base → Bool)
local notation "I" => (base.issuerSetup bp2).issuerModel keyGen key sign
local notation "VR" => verifier base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
variable (schema : Schema L base.transfer.bx limbs)
variable {State Nonce : Type}
local notation "Ctx" => PublicPrefix schema (I).PK BlsG1 State honest controlled
local notation "Row" => LayoutRow base × WalletLog honest
local notation "E" => RegisteredEvidence schema base (I).PK Nonce honest controlled

/-- On one admitted nonexceptional original, the completed evidence
selects a physical z and all selected-address freshness conditions hold. -/
theorem nonexception_picked_inputs (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat) (ctx : Ctx) (n : Nonce) (reads : List PrefixHashRead)
    (H : ByteArray → BindingDigest)
    (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row)
    (x : PartnerCoins limbs base.transfer.reps T U V)
    (rows : List Row) (e : E) (c : Center) (a : Obs)
    (rowsEq : rows = evalCollect (fun j => family (x,j))
      (selectOriginal (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 [])
    (evidenceEq : registeredEvidence base I schema p ctx n reads rows = some e)
    (center : rowCenter base (family (x,.inl ())) = some c)
    (parsedObs : (family (x,.inl ())).1.parsed = some a)
    (admit : publicAdmission base pairing bp2 p valid a = true)
    (clear : ¬ rowsSearchExceptional base p (publicAdmission base pairing bp2 p valid)
      (PrefixHashRead.shakeRootAt reads) (fun q => PrefixHashRead.shaAt q reads)
      H rows S T U V)
    (complete : completePartners base I schema p valid S T U V
      (publicAdmission base pairing bp2 p valid) e) :
    ∃ z : PickedRows Row p limbs S T U V,
      pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
        (nativeSearchCheck base I VR p (fun _ => true) tomGT tomHT valid)
        S T U V rows = some z ∧ z.shake ≠ none ∧ ¬z.auxMiss ∧
      (∀ (j : Fin limbs) (t : Fin base.transfer.reps),
        PrefixHashRead.shaAt (transferAddress c.binding j t) reads = none) ∧
      (∀ r : Option (PARoles p), let k := r.map (scheduledRound p)
        PrefixHashRead.shaAt (firstAddress H (roleInput k c.binding) (roleDST k)) reads = none) ∧
      PrefixHashRead.shaAt (blockKey c.bbsSeed.val 1 bbsTag) reads = none ∧
      ¬ scheduledFieldCollision base p H c a (fun j => family (x,j)) := by
  obtain ⟨z,picked,present,allAux⟩ := completePartners_physical_picker base pairing bp2
    keyGen key sign issuer point nondegenerate other plugins ok schema p valid S T U V
    ctx n reads rows e evidenceEq complete
  have last : rows.getLast? = some (family (x,.inl ())) := by
    rw [rowsEq]
    exact registeredSchedule_oldest p (fun j => family (x,j)) (rowCenter base)
  have fresh := registeredNonexception_fresh base p
    (publicAdmission base pairing bp2 p valid) S T U V reads H rows
    (family (x,.inl ())) c a last center parsedObs admit clear
  have noCollision := no_scheduledFieldCollision_of_nonexception base pairing bp2 p valid S T U V reads H
    family x rows c a rowsEq center parsedObs admit clear
  exact ⟨z,picked,present,allAux,fresh.2.1,fresh.2.2.1,fresh.2.2.2.1,noCollision⟩

end DeviceBinding.AnonymousEnrollment.Search.Runtime
