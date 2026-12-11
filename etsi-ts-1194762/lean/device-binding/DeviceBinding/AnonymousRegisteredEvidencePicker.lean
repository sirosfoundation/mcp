-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredEvidenceIdentity
import DeviceBinding.AnonymousRegisteredFailureSplit
import DeviceBinding.AnonymousSearchPublicAdmission

/-! Transport a completed evidence picker to the exact physical row list. -/
namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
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

/-- A completed evidence value selects the same physical rows under the
native checker used by the supported-family theorem. -/
theorem completePartners_physical_picker (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat) (ctx : Ctx) (n : Nonce) (reads : List PrefixHashRead)
    (rows : List Row) (e : E)
    (evidenceEq : registeredEvidence base I schema p ctx n reads rows = some e)
    (complete : completePartners base I schema p valid S T U V
      (publicAdmission base pairing bp2 p valid) e) :
    ∃ z, pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      (nativeSearchCheck base I VR p (fun _ => true) tomGT tomHT valid)
      S T U V rows = some z ∧ z.shake ≠ none ∧ ¬z.auxMiss := by
  have hrows := Search.registeredEvidence_some_rows base I schema p ctx n reads rows e evidenceEq
  obtain ⟨z,picked,present,allAux⟩ := complete
  refine ⟨z,?_,present,allAux⟩
  rw [← hrows]
  rw [publicAdmission_eq base pairing bp2 keyGen key sign issuer point nondegenerate
    other plugins ok p valid]
  exact picked

end DeviceBinding.AnonymousEnrollment.Search.Runtime
