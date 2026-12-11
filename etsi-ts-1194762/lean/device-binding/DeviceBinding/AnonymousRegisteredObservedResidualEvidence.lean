-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredObservedResidualSplit
import DeviceBinding.AnonymousRegisteredRelationSelectedBound

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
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
variable {State Nonce : Type} [SampleableType Nonce]
variable (schema : Schema L base.transfer.bx limbs) (encode : Nonce → AnnexVerifierNonce)
local notation "E" => RegisteredEvidence schema base (I).PK Nonce honest controlled
local notation "TraceOut" => Option ((ByteArray → BindingDigest) × (K × E)) × Bool × Bool × Bool

/-- Event split in the exact output-only relation predicates used by the T6–T8 bounds. -/
theorem registeredAnnotatedObservedBreak_cases_evidence
    (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (z : TraceOut)
    (bad : RegisteredAnnotatedObservedBreak base pairing bp2 keyGen key sign issuer point
      nondegenerate other plugins ok schema encode p valid S T U V z.1) :
    let check := publicAdmission base pairing bp2 p valid
    let rel := registeredRelationEvidenceOutput base I VR schema encode p S T U V valid tomGT tomHT
      check (Option.map (fun x => x.2.2) z.1)
    RegisteredAnnotatedIssuerWins base I VR schema encode p valid S T U V check z.1 ∨
    IsGenRel (allGens (VR).core.sg base.pedersen) rel.1 ∨
    IsGenRel [tomGT,tomHT] rel.2.1 ∨
    IsGenRel (allGens (VR).core.sg base.pedersen) rel.2.2 ∨
    RegisteredAnnotatedSelectedBreak base I VR PT schema p valid S T U V check z := by
  have split := registeredAnnotatedObservedBreak_cases base pairing bp2 keyGen key sign
    issuer point nondegenerate other plugins ok schema encode p valid S T U V z bad
  dsimp only at split ⊢
  have hEq := registeredRelationOutput_eqEvidence base I VR schema encode p S T U V
    valid tomGT tomHT (publicAdmission base pairing bp2 p valid)
    (Option.map (fun x => x.2.2) z.1,fun _ => [])
  simpa only [hEq] using split

end DeviceBinding.AnonymousEnrollment.Search.Runtime
