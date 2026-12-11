-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSelectedObservedCover
import DeviceBinding.AnonymousRegisteredIssuerResidualBound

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

omit [SampleableType Nonce] in
/-- The observed clean residual is exactly one of the publicly scored T3–T8
same-output events; no experiment is changed in this pointwise split. -/
theorem registeredAnnotatedObservedBreak_cases
    (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (z : TraceOut)
    (bad : RegisteredAnnotatedObservedBreak base pairing bp2 keyGen key sign issuer point
      nondegenerate other plugins ok schema encode p valid S T U V z.1) :
    let check := publicAdmission base pairing bp2 p valid
    let rel := registeredRelationOutput base I VR schema p S T U V encode valid tomGT tomHT
      check (Option.map (fun x => x.2.2) z.1,fun _ => [])
    RegisteredAnnotatedIssuerWins base I VR schema encode p valid S T U V check z.1 ∨
    IsGenRel (allGens (VR).core.sg base.pedersen) rel.1 ∨
    IsGenRel [tomGT,tomHT] rel.2.1 ∨
    IsGenRel (allGens (VR).core.sg base.pedersen) rel.2.2 ∨
    RegisteredAnnotatedSelectedBreak base I VR PT schema p valid S T U V check z := by
  intro check rel
  obtain ⟨H,k,e,z0,a,same,picked,parsedRow,wins⟩ := bad
  dsimp only [PublicObservedWinsAt] at wins
  rcases wins with forge | key | gen | tom | ped | selected
  · left
    exact ⟨H,k,e,z0,a,same,picked,parsedRow,Or.inl forge⟩
  · left
    exact ⟨H,k,e,z0,a,same,picked,parsedRow,Or.inr key⟩
  · right; left
    simpa only [rel,same,Option.map_some] using gen
  · right; right; left
    simpa only [rel,same,Option.map_some] using tom
  · right; right; right; left
    simpa only [rel,same,Option.map_some] using ped
  · right; right; right; right
    exact ⟨H,k,e,same,selected⟩

end DeviceBinding.AnonymousEnrollment.Search.Runtime
