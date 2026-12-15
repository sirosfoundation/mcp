-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9FirstAcceptingRecovery
import DeviceBinding.SigningCutoff

/-! Run-count threshold for joint recovery in the logical mixed oracle. -/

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

local notation "Accepted" => realLayoutOriginalAccepted (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate encodeNonce
local notation "Original" => fourSlotOriginalRawAcceptExp (profile := profile) (deviceCodec base) V D
  p256_order_annihilates messageHash base.pedersen tomGT tomHT (fun _ => true) C P policy encodeNonce SlotNonce

private abbrev CountSlots {n : Nat} (T : Fin n → Type) := (i : Fin n) → T i

local notation "Payload" => IssuanceCertificate Decorated (CountSlots Siblings)
  (Fin L → RawIssuerMessage) (List (BLSScalar × BLSScalar) × (Fin L → BLSScalar) × BlsG1 × BLSScalar)
  (CountSlots (fun p : Fin 3 => List (BLSScalar × BLSScalar) × Meaning.Wit (PairSocket.meaning X p)))
local notation "Observation" => RecoveryObservation Decorated K (Fin L → RawIssuerMessage) Nonce Payload
local notation "Observe" => recoveryObservation base date pm digest pairing bp2 messageHash keyGen
  key sign issuer point nondegenerate policy
local notation "Reader" => readIssuanceCertificate base date pm digest pairing bp2 messageHash
  keyGen key sign issuer point nondegenerate policy
local notation "Valid" => CertificateValid base date pm digest pairing bp2 messageHash keyGen key sign
  issuer point nondegenerate policy encodeNonce

local notation "Extract" => fourEntryCertificateExtractorFirstAccepting base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate policy


/-- The probability of accepting without a valid certificate within T runs.
This inequality concerns the uncapped algorithm and counts the initial run. -/
theorem fourEntryFirstAccepting_threshold
    (injectiveNonce : Function.Injective encodeNonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (T : ℕ) (positive : 0 < T) (A : Adv) (q₁ q₂ : Nat)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← (Extract A q₂)}[Accepted z.1.issuerKey z.1.nonce z.1.original] =
      adv (fourSlotOriginalRawAcceptExp (deviceCodec base) V D p256_order_annihilates messageHash
        base.pedersen tomGT tomHT (fun _ => true) C P policy encodeNonce SlotNonce A) ∧
    Pr{let z ← (Extract A q₂)}[Accepted z.1.issuerKey z.1.nonce z.1.original ∧
      ¬ (z.2 ≤ T ∧ ∃ c, z.1.certificate = some c ∧ c.original = z.1.original ∧
        Valid z.1.issuerKey z.1.issuances z.1.nonce c)] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
      ((q₂ + 8) * fourEll profile limbs base.transfer.reps base.transfer.bc : ℝ≥0∞) /
        Fintype.card Answer +
      FirstAccepting.B_FA X policy.encode policy.admits (Decorate A) (q₂ + 4) (Disclosed ∘ Prod.fst) +
      ((q₂ : ℝ≥0∞) + 9) / (T : ℝ≥0∞) ∧
    expRuns (Extract A q₂) ≤ (q₂ : ℝ≥0∞) + 9 := by
  obtain ⟨marginal, loss, runs⟩ := fourEntryJointRecoveryFirstAccepting base date pm digest pairing bp2
    messageHash keyGen key sign issuer point nondegenerate policy encodeNonce injectiveNonce
    checkedMap seedChecks deviceChecks A q₁ q₂ hq₁ hq₂ (profile := profile)
  have tail := (Signing.runCount_tail (Extract A q₂) T positive).trans
    (ENNReal.div_le_div_right runs _)
  refine ⟨marginal, ?_, runs⟩
  refine le_trans ?_ (add_le_add loss tail)
  refine le_trans (prEvent_mono _ _ _ ?_) (prEvent_or_le _ _ _)
  rintro z ⟨acc, miss⟩
  by_cases le : z.2 ≤ T
  · exact Or.inl ⟨acc, fun ok => miss ⟨le,ok⟩⟩
  · exact Or.inr (Nat.lt_of_not_ge le)

end DeviceBinding.AcceptedTranscript.G9
