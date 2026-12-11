-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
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

/-- An exact fixed-row picked break becomes the reached output event.
Issuer-key agreement comes from the actual registered evidence prefix. -/
theorem pickedBreak_fixedZ_reached (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat) (ctx : Ctx) (n : Nonce) (reads : List PrefixHashRead)
    (rows : List Row) (e : E) (k : K) (z : PickedRows Row p limbs S T U V)
    (original : Row) (a : Obs) (out : Option E × Logs honest)
    (ext table : ByteArray → BindingDigest)
    (some_e : out.1 = some e)
    (evidenceEq : registeredEvidence base I schema p ctx n reads rows = some e)
    (pickedNative : pickRegistered base p
      (valid.challengeMax.trans (by decide : 128 ≤ 256))
      (nativeSearchCheck base I VR p (fun _ => true) tomGT tomHT valid)
      S T U V rows = some z)
    (old : z.original = original)
    (last : rows.getLast? = some original)
    (parsedObs : original.1.parsed = some a)
    (prefixIssuer : ctx.issuerKey = issuer)
    (honestIssuer : issuer = (I).pk k)
    (accepted : RetainedAcceptance BlsG1 L limbs)
    (bad : PickedBreak base I VR PT schema p valid S T U V
      (byteOriginal (fun m => (encode m).val) e.original) accepted k z a
      ext table tomGT tomHT) :
    ReachedPickedBreakAt base I VR PT schema encode p valid S T U V
      (publicAdmission base pairing bp2 p valid) ext table tomGT tomHT out := by
  have selected := selectedPhysicalEvidence_identity base pairing bp2 keyGen key sign issuer
    point nondegenerate other plugins ok schema p valid S T U V ctx n reads encode rows e z
    original evidenceEq pickedNative old last
  obtain ⟨_,picked,_,_⟩ := selected
  have ha : z.original.1.parsed = some a := by rw [old]; exact parsedObs
  have hprefix := Search.registeredEvidence_prefix base I schema p ctx n reads rows e evidenceEq
  have issuerEq : e.original.issuerKey = (I).pk k :=
    hprefix.2.1.trans (prefixIssuer.trans honestIssuer)
  exact ⟨e,z,a,accepted,k,some_e,issuerEq,picked,ha,bad⟩

end DeviceBinding.AnonymousEnrollment.Search.Runtime
