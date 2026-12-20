-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9ReturnedCertificate
import DeviceBinding.G9RecoveryFailure

/-! # G9: a returned four-entry certificate for the accepted original. -/

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9

open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)
variable (digest : ByteArray → BindingDigest)
local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile} (messageHash : ByteArray → P256Scalar)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable {Nonce : Type} [SampleableType Nonce] [Fintype Nonce]
variable (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)

local notation "R" => originalScalarReads base date pm digest
local notation "V" => registeredScalarPorts base pairing bp2 O W date pm R
local notation "D" => runtimeDevicePort base O
local notation "C" => runtimeBbsCorePort base pairing bp2 O W keyGen key sign issuer point nondegenerate
local notation "P" => registeredPlugins base pairing bp2 O W date pm R
local notation "Answer" => MixedChallenge profile limbs base.transfer.reps base.transfer.bc
local notation "Decorated" => Output × (Fin 4 → Answer)
local notation "S" => setting (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true)
local notation "X" => socket (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true) C P
local notation "I" => BbsIssuerSetup.issuerModel (base.issuerSetup bp2) keyGen key sign
local notation "SlotNonce" => registeredSlotNonce base pairing bp2 O W date pm R
local notation "Binds" => directNonce encodeNonce SlotNonce
local notation "Disclosed" => runtimeRawDisclosed base O policy
local notation "Adv" => UnfAdv Key Answer BLSScalar BlsG1 RawIssuerMessage Nonce Output
  (ConfiguredBbsPublicKey (base.issuerSetup bp2)) L
local notation "Decorate" => decorateOriginalUnforgeAdv (keys (deviceCodec base) V D)
local notation "Siblings" => (fun i : Fin 4 => Proof (profile := profile) (deviceCodec base) V i)
local notation "Recovered" => K × List (Fin L → RawIssuerMessage) × Nonce × ExtOut Decorated Siblings
local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (policy.encode (M (base.layout.layout.limbsSignedIndex j)))))

private abbrev ReturnedValues {n : Nat} (T : Fin n → Type) := (i : Fin n) → T i

local notation "Payload" => IssuanceCertificate Decorated (ReturnedValues Siblings)
  (Fin L → RawIssuerMessage) (List (BLSScalar × BLSScalar) × (Fin L → BLSScalar) × BlsG1 × BLSScalar)
  (ReturnedValues (fun p : Fin 3 => List (BLSScalar × BLSScalar) × Meaning.Wit (PairSocket.meaning X p)))

/-- Experiment output. The issuer key and log are experiment bookkeeping. The
certificate reader uses the issuance log, the original and the returned siblings. -/
structure RecoveryObservation (OutputT IssuerKey Record NonceT Cert : Type) where
  original : OutputT
  issuerKey : IssuerKey
  issuances : List Record
  nonce : NonceT
  certificate : Option Cert

local notation "Observation" => RecoveryObservation Decorated K (Fin L → RawIssuerMessage) Nonce Payload
local notation "Coupled" => realLayoutRecoveryWithOriginal (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate policy
local notation "Accepted" => realLayoutOriginalAccepted (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate encodeNonce
local notation "Valid" => CertificateValid base date pm digest pairing bp2 messageHash keyGen key sign
  issuer point nondegenerate policy encodeNonce

/-- Materialize all component returns after the search. No additional runs of the prover. -/
noncomputable def recoveryObservation (z : Decorated × Recovered) : Observation :=
  ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, readIssuanceCertificate base date pm digest pairing bp2
    messageHash keyGen key sign issuer point nondegenerate policy z.2⟩
local notation "Observe" => recoveryObservation base date pm digest pairing bp2 messageHash keyGen
  key sign issuer point nondegenerate policy

/-- The compatible-sibling extractor returning the retained original, the certificate,
and the count of complete phase-2 prover runs (including the original). -/
noncomputable def fourEntryCertificateExtractor (A : Adv) (q₂ : Nat) : ProbComp (Observation × Nat) :=
  (fun z => (Observe z.1, z.2)) <$> Coupled A q₂

local notation "Extract" => fourEntryCertificateExtractor base date pm digest pairing bp2 messageHash
  keyGen key sign issuer point nondegenerate policy

/-- For every nonce-qualified original acceptance, including those for which a satisfying
issuance already exists, bound the mass with no valid certificate on that very run.
The actual compatible-sibling search supplies both probability and cost. -/
theorem fourEntryJointRecovery
    (injectiveNonce : Function.Injective encodeNonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (A : Adv) (q₁ q₂ : Nat)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← (Extract A q₂)}[Accepted z.1.issuerKey z.1.nonce z.1.original] =
      adv (fourSlotOriginalRawAcceptExp (deviceCodec base) V D p256_order_annihilates messageHash
        base.pedersen tomGT tomHT (fun _ => true) C P policy encodeNonce SlotNonce A) ∧
    Pr{let z ← (Extract A q₂)}[Accepted z.1.issuerKey z.1.nonce z.1.original ∧
      ¬ ∃ c, z.1.certificate = some c ∧ c.original = z.1.original ∧
        Valid z.1.issuerKey z.1.issuances z.1.nonce c] ≤
      fourSlotRawUnforgeBound (deviceCodec base) V D p256_order_annihilates messageHash
        base.pedersen tomGT tomHT (fun _ => true) C P policy Disclosed (Decorate A) q₁ (q₂ + 4) ∧
    expRuns (Extract A q₂) ≤ 1 + ((q₂ + 8) * fourEll profile limbs base.transfer.reps base.transfer.bc : ℝ≥0∞) := by
  classical
  have bound := realLayoutRecoveryFailure base date pm digest pairing bp2 messageHash keyGen key
    sign issuer point nondegenerate policy encodeNonce injectiveNonce checkedMap seedChecks
    deviceChecks A q₁ q₂ hq₁ hq₂
  refine ⟨?_, ?_, ?_⟩
  · have marginal := (realLayoutRecoveryWithOriginal_accept base date pm digest pairing bp2 messageHash
      keyGen key sign issuer point nondegenerate policy encodeNonce A q₂ hq₂).prEvent_eq (· = true)
    simpa only [fourEntryCertificateExtractor, prEvent_map, recoveryObservation, adv, decide_eq_true_eq]
      using marginal
  · rw [fourEntryCertificateExtractor, prEvent_map]
    refine (prEvent_mono_of_support _ _ _ fun z hz bad => ?_).trans bound.1
    refine ⟨bad.1, fun hj => ?_⟩
    obtain ⟨c, hc, hr, valid⟩ := certificate_of_joint base date pm digest pairing bp2 messageHash
      keyGen key sign issuer point nondegenerate policy encodeNonce z.1.2 hj
    have same := realLayoutRecoveryWithOriginal_agrees base date pm digest pairing bp2 messageHash
      keyGen key sign issuer point nondegenerate policy A q₂ hz hr
    exact bad.2 ⟨c, hc, same.symm, valid⟩
  · rw [fourEntryCertificateExtractor, expRuns_eq_expectedCalls, expectedCalls_map_output,
      ← expRuns_eq_expectedCalls]
    exact bound.2

end DeviceBinding.AcceptedTranscript.G9
